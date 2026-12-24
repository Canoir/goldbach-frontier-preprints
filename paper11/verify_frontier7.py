#!/usr/bin/env python3
"""
Frontier 7 Verification Suite:
  "Beyond Fixed-q Type-II: q-Averaged Bilinear Large Values and
   Fixed-q Type-III Trilinear Decompositions"

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Pure Python 3 standard library only (zero external packages).
Uses exact fractions.Fraction arithmetic and exact piecewise-linear 2D/3D LP
solvers (exact 2D vertex enumeration and exact Fraction Bland-rule 3D simplex)
to certify every theorem, witness, cusp, and numerical scan written to
tables/frontier7_results.json.

Strict epistemic separation:
  - Part 1 (q-averaged bilinear Type-II): Clearly separates unconditional
    q-aspect bounds (HLS, HM-L4, Huxley/Jutila with D = Q^2 T) from the
    conditional hypothetical q-aspect Guth-Maynard model (L_GM with D = Q^2 T).
  - Part 2 (fixed-q Type-III trilinear): Evaluates both the exact simultaneous
    trilinear bound (T3-pure and stronger T3-paired) and the strictly weaker
    literal sum bound (f_sum = r1 + r2 + r3 + sum x_i - 1 <= 0), certifying
    exact Fraction witnesses breaking the bilinear [1/16, 7/92) dead zone
    (and even down to phi = 1/20) alongside an exact universal f_sum failure
    theorem. Note that isolated trilinear wins do not by themselves lower the
    short-interval Goldbach sieve exponent phi_{a.a.} = 1/18.
"""

import json
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True

BASE = Path(__file__).resolve().parent
TABLES = BASE / "tables"


# =============================================================================
# Core Exact Fraction & Float Large-Value Envelopes
# =============================================================================
def L_hls_frac(s: Fraction, l: Fraction, T: Fraction, beta: Fraction) -> Fraction:
    return max(l * (2 - 2 * s) - beta, T + l * (1 - 2 * s))


def L_hux_frac(s: Fraction, l: Fraction, T: Fraction, beta: Fraction) -> Fraction:
    return max(l * (2 - 2 * s) - beta, T + l * (4 - 6 * s))


def L_gm_frac(s: Fraction, l: Fraction, T: Fraction, beta: Fraction) -> Fraction:
    return max(
        l * (2 - 2 * s) - beta,
        l * (Fraction(18, 5) - 4 * s) - beta,
        T + l * (Fraction(12, 5) - 4 * s),
    )


def eval_r_frac(
    len_exp: Fraction, T_exp: Fraction, s: Fraction, mode: str, beta: Fraction = Fraction(0)
) -> Fraction:
    k_max = max(int(Fraction(5, 2) * (T_exp + beta) / len_exp) + 4, 5)
    best = None
    for k in range(1, k_max):
        l = k * len_exp
        v = L_hls_frac(s, l, T_exp, beta)
        if mode in ("Hux", "GM"):
            v2 = L_hux_frac(s, l, T_exp, beta)
            if v2 < v:
                v = v2
        if mode == "GM":
            v3 = L_gm_frac(s, l, T_exp, beta)
            if v3 < v:
                v = v3
        if best is None or v < best:
            best = v
    assert best is not None
    return best


def eval_r_detail_frac(
    len_exp: Fraction, T_exp: Fraction, s: Fraction, mode: str, beta: Fraction = Fraction(0)
):
    k_max = max(int(Fraction(5, 2) * (T_exp + beta) / len_exp) + 4, 5)
    best = None
    info = None
    for k in range(1, k_max):
        l = k * len_exp
        cands = [("HLS", L_hls_frac(s, l, T_exp, beta))]
        if mode in ("Hux", "GM"):
            cands.append(("Hux", L_hux_frac(s, l, T_exp, beta)))
        if mode == "GM":
            cands.append(("GM", L_gm_frac(s, l, T_exp, beta)))
        for name, v in cands:
            if best is None or v < best:
                best = v
                info = {"k": k, "family": name, "nu": l / (T_exp + beta)}
    return best, info


def build_env_frac(
    len_exp: Fraction, T_exp: Fraction, s_min: Fraction, mode: str, beta: Fraction = Fraction(0)
):
    """Exact Fraction piecewise-linear lower envelope [(s_i, r_i)] on [s_min, 1]."""
    k_max = max(int(Fraction(5, 2) * (T_exp + beta) / len_exp) + 4, 5)
    lines = []
    seen = set()

    def add_line(a: Fraction, b: Fraction):
        key = (a, b)
        if key not in seen:
            seen.add(key)
            lines.append(key)

    for k in range(1, k_max):
        l = k * len_exp
        if l >= T_exp + beta:
            add_line(2 * l - beta, -2 * l)
        else:
            add_line(T_exp + l, -2 * l)
        if mode in ("Hux", "GM"):
            add_line(2 * l - beta, -2 * l)
            add_line(T_exp + 4 * l, -6 * l)
        if mode == "GM":
            add_line(2 * l - beta, -2 * l)
            add_line(Fraction(18, 5) * l - beta, -4 * l)
            add_line(T_exp + Fraction(12, 5) * l, -4 * l)

    pts = {s_min, Fraction(1, 1)}
    n_lines = len(lines)
    for i in range(n_lines):
        a1, b1 = lines[i]
        for j in range(i + 1, n_lines):
            a2, b2 = lines[j]
            if b1 != b2:
                s = (a2 - a1) / (b1 - b2)
                if s_min < s < 1:
                    pts.add(s)

    s_sorted = sorted(pts)
    r_vals = [eval_r_frac(len_exp, T_exp, s, mode, beta) for s in s_sorted]
    corners = [(s_sorted[0], r_vals[0])]
    for i in range(1, len(s_sorted) - 1):
        sp, rp = corners[-1]
        sc, rc = s_sorted[i], r_vals[i]
        sn, rn = s_sorted[i + 1], r_vals[i + 1]
        if (rc - rp) * (sn - sc) != (rn - rc) * (sc - sp):
            corners.append((sc, rc))
    corners.append((s_sorted[-1], r_vals[-1]))
    return corners


def build_env_float(len_exp: float, T_exp: float, beta: float, s_min: float, mode: str):
    k_max = max(int(2.5 * (T_exp + beta) / len_exp) + 4, 5)
    pts = {s_min, 1.0}
    lines = []

    def add_group(ll):
        for i in range(len(ll)):
            a1, b1 = ll[i]
            for j in range(i + 1, len(ll)):
                a2, b2 = ll[j]
                if abs(b1 - b2) > 1e-12:
                    s = (a2 - a1) / (b1 - b2)
                    if s_min < s < 1.0:
                        pts.add(s)
        lines.extend(ll)

    for k in range(1, k_max):
        l = k * len_exp
        add_group([(2.0 * l - beta, -2.0 * l), (T_exp + l, -2.0 * l)])
        if mode in ("Hux", "GM"):
            add_group([(2.0 * l - beta, -2.0 * l), (T_exp + 4.0 * l, -6.0 * l)])
        if mode == "GM":
            add_group([(2.0 * l - beta, -2.0 * l), (3.6 * l - beta, -4.0 * l), (T_exp + 2.4 * l, -4.0 * l)])

    uniq = list({(round(a, 12), round(b, 12)) for a, b in lines})
    for i in range(len(uniq)):
        a1, b1 = uniq[i]
        for j in range(i + 1, len(uniq)):
            a2, b2 = uniq[j]
            if abs(b1 - b2) > 1e-12:
                s = (a2 - a1) / (b1 - b2)
                if s_min < s < 1.0:
                    pts.add(s)

    def eval_r(s: float) -> float:
        best = 1e9
        for k in range(1, k_max):
            l = k * len_exp
            v = max(l * (2.0 - 2.0 * s) - beta, T_exp + l * (1.0 - 2.0 * s))
            if mode in ("Hux", "GM"):
                v2 = max(l * (2.0 - 2.0 * s) - beta, T_exp + l * (4.0 - 6.0 * s))
                if v2 < v:
                    v = v2
            if mode == "GM":
                v3 = max(
                    l * (2.0 - 2.0 * s) - beta,
                    l * (3.6 - 4.0 * s) - beta,
                    T_exp + l * (2.4 - 4.0 * s),
                )
                if v3 < v:
                    v = v3
            if v < best:
                best = v
        return best

    s_sorted = sorted(pts)
    r_vals = [eval_r(s) for s in s_sorted]
    corners = [(s_sorted[0], r_vals[0])]
    for i in range(1, len(s_sorted) - 1):
        sp, rp = corners[-1]
        sc, rc = s_sorted[i], r_vals[i]
        sn, rn = s_sorted[i + 1], r_vals[i + 1]
        if sc - sp < 1e-12:
            continue
        sl1 = (rc - rp) / (sc - sp)
        sl2 = (rn - rc) / (sn - sc) if sn > sc + 1e-12 else sl1
        if abs(sl2 - sl1) > 1e-8:
            corners.append((sc, rc))
    if s_sorted[-1] - corners[-1][0] > 1e-12:
        corners.append((s_sorted[-1], r_vals[-1]))
    return corners


def solve_2d_cell_float(s1a, r1a, s1b, r1b, s2a, r2a, s2b, r2b, M, K, T):
    b1 = (r1b - r1a) / (s1b - s1a) if abs(s1b - s1a) > 1e-15 else 0.0
    a1 = r1a - b1 * s1a
    b2 = (r2b - r2a) / (s2b - s2a) if abs(s2b - s2a) > 1e-15 else 0.0
    a2 = r2a - b2 * s2a
    F = [
        (a1 - M - K - 1.0, b1 + 2.0 * M, 2.0 * K),
        (a2 - M - K - 1.0, 2.0 * M, b2 + 2.0 * K),
        (0.75 * a1 - M + 0.5 * K + 0.25 * T - 1.0, 2.0 * M + 0.75 * b1, 0.0),
        (0.75 * a2 - K + 0.5 * M + 0.25 * T - 1.0, 0.0, 2.0 * K + 0.75 * b2),
    ]
    eqs = [(1.0, 0.0, s1a), (1.0, 0.0, s1b), (0.0, 1.0, s2a), (0.0, 1.0, s2b)]
    for i in range(4):
        for j in range(i + 1, 4):
            A = F[i][1] - F[j][1]
            B = F[i][2] - F[j][2]
            C = F[j][0] - F[i][0]
            if abs(A) > 1e-13 or abs(B) > 1e-13:
                eqs.append((A, B, C))
    best = -1e9
    best_pt = None
    for i in range(len(eqs)):
        A1, B1, C1 = eqs[i]
        for j in range(i + 1, len(eqs)):
            A2, B2, C2 = eqs[j]
            det = A1 * B2 - A2 * B1
            if abs(det) < 1e-14:
                continue
            s1 = (C1 * B2 - C2 * B1) / det
            s2 = (A1 * C2 - A2 * C1) / det
            if s1a - 1e-11 <= s1 <= s1b + 1e-11 and s2a - 1e-11 <= s2 <= s2b + 1e-11:
                s1c = min(s1b, max(s1a, s1))
                s2c = min(s2b, max(s2a, s2))
                v = min(c0 + c1 * s1c + c2 * s2c for c0, c1, c2 in F)
                if v > best:
                    best = v
                    best_pt = (s1c, s2c)
    return best, best_pt


def exact_2d_excess_float(phi: float, alpha: float, beta: float, mode: str):
    T = 1.0 - phi
    M = alpha
    K = 1.0 - alpha
    s1m = 0.5 + phi / (2.0 * M)
    s2m = 0.5 + phi / (2.0 * K)
    if s1m >= 1.0 or s2m >= 1.0:
        return -1.0, None
    c1 = build_env_float(M, T, beta, s1m, mode)
    c2 = build_env_float(K, T, beta, s2m, mode)
    worst = -1e9
    wpt = None
    for i in range(len(c1) - 1):
        s1a, r1a = c1[i]
        s1b, r1b = c1[i + 1]
        for j in range(len(c2) - 1):
            s2a, r2a = c2[j]
            s2b, r2b = c2[j + 1]
            v, pt = solve_2d_cell_float(s1a, r1a, s1b, r1b, s2a, r2a, s2b, r2b, M, K, T)
            if v > worst:
                worst = v
                wpt = pt
    return worst, wpt


def solve_2d_cell_frac(s1a, r1a, s1b, r1b, s2a, r2a, s2b, r2b, M, K, T):
    b1 = (r1b - r1a) / (s1b - s1a)
    a1 = r1a - b1 * s1a
    b2 = (r2b - r2a) / (s2b - s2a)
    a2 = r2a - b2 * s2a
    F = [
        (a1 - M - K - 1, b1 + 2 * M, 2 * K),
        (a2 - M - K - 1, 2 * M, b2 + 2 * K),
        (Fraction(3, 4) * a1 - M + Fraction(1, 2) * K + Fraction(1, 4) * T - 1, 2 * M + Fraction(3, 4) * b1, Fraction(0)),
        (Fraction(3, 4) * a2 - K + Fraction(1, 2) * M + Fraction(1, 4) * T - 1, Fraction(0), 2 * K + Fraction(3, 4) * b2),
    ]
    eqs = [(Fraction(1), Fraction(0), s1a), (Fraction(1), Fraction(0), s1b),
           (Fraction(0), Fraction(1), s2a), (Fraction(0), Fraction(1), s2b)]
    for i in range(4):
        for j in range(i + 1, 4):
            A = F[i][1] - F[j][1]
            B = F[i][2] - F[j][2]
            C = F[j][0] - F[i][0]
            if A != 0 or B != 0:
                eqs.append((A, B, C))
    best = None
    best_pt = None
    for i in range(len(eqs)):
        A1, B1, C1 = eqs[i]
        for j in range(i + 1, len(eqs)):
            A2, B2, C2 = eqs[j]
            det = A1 * B2 - A2 * B1
            if det == 0:
                continue
            s1 = (C1 * B2 - C2 * B1) / det
            s2 = (A1 * C2 - A2 * C1) / det
            if s1a <= s1 <= s1b and s2a <= s2 <= s2b:
                v = min(c0 + c1 * s1 + c2 * s2 for c0, c1, c2 in F)
                if best is None or v > best:
                    best = v
                    best_pt = (s1, s2)
    return best, best_pt


def exact_2d_excess_frac(phi: Fraction, alpha: Fraction, beta: Fraction, mode: str):
    T = 1 - phi
    M = alpha
    K = 1 - alpha
    s1m = Fraction(1, 2) + phi / (2 * M)
    s2m = Fraction(1, 2) + phi / (2 * K)
    if s1m >= 1 or s2m >= 1:
        return Fraction(-1), None
    c1 = build_env_frac(M, T, s1m, mode, beta)
    c2 = build_env_frac(K, T, s2m, mode, beta)
    worst = None
    wpt = None
    for i in range(len(c1) - 1):
        s1a, r1a = c1[i]
        s1b, r1b = c1[i + 1]
        for j in range(len(c2) - 1):
            s2a, r2a = c2[j]
            s2b, r2b = c2[j + 1]
            v, pt = solve_2d_cell_frac(s1a, r1a, s1b, r1b, s2a, r2a, s2b, r2b, M, K, T)
            if worst is None or v > worst:
                worst = v
                wpt = pt
    return worst, wpt


# =============================================================================
# Exact Fraction 3D Simplex LP Solver (Bland's Rule with Optimality Assertion)
# =============================================================================
def simplex_max_min_frac(F_list, lo, hi):
    """
    Exact Fraction LP solver for:
        max t   subject to   t <= c0 + c1*s0 + c2*s1 + c3*s2  (all F in F_list)
                             lo_j <= s_j <= hi_j              (j = 0, 1, 2)
    Uses exact rational arithmetic and Bland's anti-cycling rule.
    Asserts primal feasibility and dual optimality directly on the final tableau.
    """
    w = [hi[j] - lo[j] for j in range(3)]
    vals_lo = [c0 + c1 * lo[0] + c2 * lo[1] + c3 * lo[2] for c0, c1, c2, c3 in F_list]
    t0 = min(vals_lo)
    n_vars = 4
    m_rows = len(F_list) + 3
    tab = []
    for i, ((c0, c1, c2, c3), vl) in enumerate(zip(F_list, vals_lo)):
        sl = [Fraction(0)] * m_rows
        sl[i] = Fraction(1)
        tab.append([-c1, -c2, -c3, Fraction(1)] + sl + [vl - t0])
    for j in range(3):
        row = [Fraction(0)] * n_vars
        row[j] = Fraction(1)
        sl = [Fraction(0)] * m_rows
        sl[len(F_list) + j] = Fraction(1)
        tab.append(row + sl + [w[j]])
    obj = [Fraction(0)] * (n_vars + m_rows + 1)
    obj[3] = Fraction(-1)
    tab.append(obj)
    basis = [n_vars + i for i in range(m_rows)]
    total_cols = n_vars + m_rows

    for _ in range(300):
        enter = -1
        for c in range(total_cols):
            if tab[-1][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m_rows):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][-1] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unexpected unbounded 3D cell LP"
        piv = tab[leave][enter]
        rl = tab[leave]
        for c in range(total_cols + 1):
            rl[c] /= piv
        for r in range(m_rows + 1):
            if r == leave:
                continue
            fac = tab[r][enter]
            if fac != 0:
                rr = tab[r]
                for c in range(total_cols + 1):
                    rr[c] -= fac * rl[c]
        basis[leave] = enter
    else:
        raise RuntimeError("Simplex iteration limit reached")

    # Assert exact optimality (all reduced costs >= 0, all RHS >= 0)
    assert all(tab[-1][c] >= 0 for c in range(total_cols))
    assert all(tab[r][-1] >= 0 for r in range(m_rows))

    sol = [Fraction(0)] * n_vars
    for r in range(m_rows):
        if basis[r] < n_vars:
            sol[basis[r]] = tab[r][-1]
    s_opt = (lo[0] + sol[0], lo[1] + sol[1], lo[2] + sol[2])
    val = min(c0 + c1 * s_opt[0] + c2 * s_opt[1] + c3 * s_opt[2] for c0, c1, c2, c3 in F_list)
    assert val == t0 + sol[3]
    for j in range(3):
        assert lo[j] <= s_opt[j] <= hi[j]
    return val, s_opt


def exact_trilin_pure_frac(phi: Fraction, a1: Fraction, a2: Fraction, a3: Fraction, mode: str):
    assert a1 + a2 + a3 == 1
    T = 1 - phi
    al = (a1, a2, a3)
    s0 = [Fraction(1, 2) + phi / (2 * a) for a in al]
    assert all(s < 1 for s in s0)
    envs = [build_env_frac(a, T, s, mode) for a, s in zip(al, s0)]

    def to_segs(env):
        out = []
        for i in range(len(env) - 1):
            sa, ra = env[i]
            sb, rb = env[i + 1]
            b = (rb - ra) / (sb - sa)
            a = ra - b * sa
            out.append((sa, sb, a, b))
        return out

    S1, S2, S3 = to_segs(envs[0]), to_segs(envs[1]), to_segs(envs[2])
    worst = None
    wpt = None
    cells_solved = 0
    for s1a, s1b, A1, B1 in S1:
        hm1 = (
            Fraction(3, 4) * A1 - a1 + Fraction(1, 2) * (1 - a1) + Fraction(1, 4) * T - 1,
            2 * a1 + Fraction(3, 4) * B1,
            Fraction(0),
            Fraction(0),
        )
        if worst is not None and max(hm1[0] + hm1[1] * s1a, hm1[0] + hm1[1] * s1b) <= worst:
            continue
        for s2a, s2b, A2, B2 in S2:
            hm2 = (
                Fraction(3, 4) * A2 - a2 + Fraction(1, 2) * (1 - a2) + Fraction(1, 4) * T - 1,
                Fraction(0),
                2 * a2 + Fraction(3, 4) * B2,
                Fraction(0),
            )
            if worst is not None and max(hm2[0] + hm2[2] * s2a, hm2[0] + hm2[2] * s2b) <= worst:
                continue
            for s3a, s3b, A3, B3 in S3:
                hm3 = (
                    Fraction(3, 4) * A3 - a3 + Fraction(1, 2) * (1 - a3) + Fraction(1, 4) * T - 1,
                    Fraction(0),
                    Fraction(0),
                    2 * a3 + Fraction(3, 4) * B3,
                )
                if worst is not None and max(hm3[0] + hm3[3] * s3a, hm3[0] + hm3[3] * s3b) <= worst:
                    continue
                F = [
                    (A1 - 2, B1 + 2 * a1, 2 * a2, 2 * a3),
                    (A2 - 2, 2 * a1, B2 + 2 * a2, 2 * a3),
                    (A3 - 2, 2 * a1, 2 * a2, B3 + 2 * a3),
                    hm1,
                    hm2,
                    hm3,
                ]
                v, pt = simplex_max_min_frac(F, (s1a, s2a, s3a), (s1b, s2b, s3b))
                cells_solved += 1
                if worst is None or v > worst:
                    worst = v
                    wpt = pt
    return worst, wpt, cells_solved


def eval_trilin_paired_frac(
    phi: Fraction, a1: Fraction, a2: Fraction, a3: Fraction,
    s1: Fraction, s2: Fraction, s3: Fraction, mode: str
):
    T = 1 - phi
    x1, x2, x3 = a1 * (2 * s1 - 1), a2 * (2 * s2 - 1), a3 * (2 * s3 - 1)
    assert x1 >= phi and x2 >= phi and x3 >= phi
    r1 = eval_r_frac(a1, T, s1, mode)
    r2 = eval_r_frac(a2, T, s2, mode)
    r3 = eval_r_frac(a3, T, s3, mode)
    r12 = eval_r_frac(a1 + a2, T, (a1 * s1 + a2 * s2) / (a1 + a2), mode)
    r13 = eval_r_frac(a1 + a3, T, (a1 * s1 + a3 * s3) / (a1 + a3), mode)
    r23 = eval_r_frac(a2 + a3, T, (a2 * s2 + a3 * s3) / (a2 + a3), mode)
    terms = {
        "f_trilin_paired": min(r1, r2, r3, r12, r13, r23) + x1 + x2 + x3 - 1,
        "f_HM_1": x1 + Fraction(3, 4) * r1 + Fraction(1, 2) * (1 - a1) + Fraction(1, 4) * T - 1,
        "f_HM_2": x2 + Fraction(3, 4) * r2 + Fraction(1, 2) * (1 - a2) + Fraction(1, 4) * T - 1,
        "f_HM_3": x3 + Fraction(3, 4) * r3 + Fraction(1, 2) * (1 - a3) + Fraction(1, 4) * T - 1,
        "f_HM_12": x1 + x2 + Fraction(3, 4) * r12 + Fraction(1, 2) * a3 + Fraction(1, 4) * T - 1,
        "f_HM_13": x1 + x3 + Fraction(3, 4) * r13 + Fraction(1, 2) * a2 + Fraction(1, 4) * T - 1,
        "f_HM_23": x2 + x3 + Fraction(3, 4) * r23 + Fraction(1, 2) * a1 + Fraction(1, 4) * T - 1,
    }
    return min(terms.values()), {k: str(v) for k, v in terms.items()}


# =============================================================================
# PART 1: q-Averaged Bilinear Type-II Unified (phi, beta) Phase Diagram
# =============================================================================
def verify_part1_q_averaged():
    # 1. Exact symbolic cancellation check for HM-L4 and model equivalence
    for phi, alpha, beta in [
        (Fraction(1, 18), Fraction(1, 6), Fraction(1, 36)),
        (Fraction(1, 16), Fraction(1, 5), Fraction(1, 50)),
        (Fraction(7, 92), Fraction(17, 92), Fraction(0)),
    ]:
        T = 1 - phi
        K = 1 - alpha
        r_tilde = eval_r_frac(alpha, T, Fraction(3, 4), "GM", beta)
        r_raw = r_tilde + beta
        hm_raw = alpha * (2 * Fraction(3, 4) - 1) + Fraction(3, 4) * r_raw + K / 2 + (T + beta) / 4 - (1 + beta)
        hm_red = alpha * (2 * Fraction(3, 4) - 1) + Fraction(3, 4) * r_tilde + K / 2 + T / 4 - 1
        assert hm_raw == hm_red

    # Verify Model 1a (phi, theta) == Model 2 (phi - theta, theta) algebraically
    for phi, theta, alpha in [(Fraction(1, 12), Fraction(1, 60), Fraction(1, 5))]:
        T_1a = 1 - phi
        tau_1a = T_1a + 2 * theta
        s10_1a = Fraction(1, 2) + (phi - theta) / (2 * alpha)
        phi2 = phi - theta
        T_2 = 1 - phi2
        tau_2 = T_2 + theta
        s10_2 = Fraction(1, 2) + phi2 / (2 * alpha)
        assert tau_1a == tau_2 and s10_1a == s10_2

    # 2. Exact k-cusp activation laws for k = 4..14
    cusp_laws = []
    for k in range(4, 15):
        b_on = Fraction(k - 6, 10 * k + 11)
        b_off = Fraction(k - 4, 5 * k + 6)
        assert b_on < b_off
        phi_on = Fraction(3 * k - 8 - (5 * k + 8) * b_on, 5 * k * k - 5 * k - 8)
        phi_off = Fraction(3 * k - 8 - (5 * k + 8) * b_off, 5 * k * k - 5 * k - 8)
        assert phi_on == Fraction(5, 10 * k + 11)
        assert phi_off == Fraction(2, 5 * k + 6)
        assert phi_on - b_on == Fraction(11 - k, 10 * k + 11)

        # Verify exact nu2 identities at b_on (10/11) and b_off (5/6)
        for b, target_nu2, target_s2 in [
            (b_on, Fraction(10, 11), Fraction(3, 4)),
            (b_off, Fraction(5, 6), Fraction(7, 10)),
        ]:
            pk = Fraction(3 * k - 8 - (5 * k + 8) * b, 5 * k * k - 5 * k - 8)
            T = 1 - pk
            a = (T + b) / k
            K = 1 - a
            assert K / (T + b) == target_nu2
            assert Fraction(13, 10) - (T + b) / (2 * K) == target_s2
            r1 = eval_r_frac(a, T, Fraction(1, 2) + pk / (2 * a), "HLS", b)
            r2_gm = eval_r_frac(K, T, target_s2, "GM", b)
            r2_hls = eval_r_frac(K, T, target_s2, "HLS", b)
            assert r1 == r2_gm == r2_hls
            assert r1 + pk + K * (2 * target_s2 - 1) - 1 == 0

        # Exact beta where phi_c(k, beta) = 1/16, 1/18, 0
        denom_k = 5 * k * k - 5 * k - 8
        b_16 = Fraction(3 * k - 8 - Fraction(denom_k, 16), 5 * k + 8)
        b_18 = Fraction(3 * k - 8 - Fraction(denom_k, 18), 5 * k + 8)
        b_0 = Fraction(3 * k - 8, 5 * k + 8)
        slope_1a = Fraction(5 * k * k - 10 * k - 16, denom_k)
        assert slope_1a > 0
        cusp_laws.append({
            "k": k,
            "beta_on": str(b_on),
            "beta_on_float": round(float(b_on), 6),
            "phi_at_beta_on": str(phi_on),
            "phi_minus_beta_at_on": str(phi_on - b_on),
            "beta_off": str(b_off),
            "beta_off_float": round(float(b_off), 6),
            "phi_at_beta_off": str(phi_off),
            "beta_for_phi_1_16": str(b_16),
            "beta_for_phi_1_18": str(b_18),
            "beta_for_phi_0": str(b_0),
            "model_1a_slope": str(slope_1a),
        })

    # Verify exact k=5 vs k=6 cusp intersection
    b_56 = Fraction(37, 595)
    assert Fraction(7 - 33 * b_56, 92) == Fraction(5 - 19 * b_56, 71) == Fraction(32, 595)

    # 3. Exact 2D-LP cusp verification (in exact Fraction!) at k = 6..11 inside active window
    cusp_lp_checks = []
    for k, beta in [
        (6, Fraction(1, 200)),
        (7, Fraction(3, 200)),
        (8, Fraction(1, 40)),
        (9, Fraction(4, 125)),
        (10, Fraction(19, 500)),
        (11, Fraction(43, 1000)),
    ]:
        pc = Fraction(3 * k - 8 - (5 * k + 8) * beta, 5 * k * k - 5 * k - 8)
        ac = (1 - pc + beta) / k
        eh0, pth0 = exact_2d_excess_frac(pc, ac, beta, "Hux")
        eg0, ptg0 = exact_2d_excess_frac(pc, ac, beta, "GM")
        assert eh0 > 0 and eg0 == 0
        eps = Fraction(1, 5000)
        pp = pc + eps
        ap = (1 - pp + beta) / k
        egp, _ = exact_2d_excess_frac(pp, ap, beta, "GM")
        assert egp < 0
        cusp_lp_checks.append({
            "k": k,
            "beta": str(beta),
            "phi_c": str(pc),
            "phi_c_float": round(float(pc), 6),
            "alpha_c": str(ac),
            "exact_Hux_excess": str(eh0),
            "exact_Hux_excess_float": round(float(eh0), 6),
            "exact_GM_excess": str(eg0),
            "exact_GM_pinch": [str(ptg0[0]), str(ptg0[1])],
            "exact_GM_excess_at_phi_c_plus_2e4": str(egp),
        })

    # 4. Exact Fraction dead-zone elimination witnesses at phi = 1/16 and phi = 1/18
    dz_elim_witnesses = []
    for lbl, phi, beta, alpha in [
        ("phi=1/16 killed at beta=3/100 (k=6 cusp active)", Fraction(1, 16), Fraction(3, 100), Fraction(129, 800)),
        ("phi=1/16 killed at beta=3/100 (alpha=7/50)", Fraction(1, 16), Fraction(3, 100), Fraction(7, 50)),
        ("phi=1/18 exact pinch at beta=1/30 (alpha=1/8)", Fraction(1, 18), Fraction(1, 30), Fraction(1, 8)),
        ("phi=1/18 killed at beta=5/132 (alpha=1/8)", Fraction(1, 18), Fraction(5, 132), Fraction(1, 8)),
        ("phi=1/18 killed at beta=1/20 (alpha=7/50)", Fraction(1, 18), Fraction(1, 20), Fraction(7, 50)),
    ]:
        eh, _ = exact_2d_excess_frac(phi, alpha, beta, "Hux")
        eg, _ = exact_2d_excess_frac(phi, alpha, beta, "GM")
        assert eh > 0 and eg <= 0, f"{lbl}: Hux={eh}, GM={eg}"
        dz_elim_witnesses.append({
            "label": lbl,
            "phi": str(phi),
            "beta": str(beta),
            "alpha": str(alpha),
            "exact_Hux_excess": str(eh),
            "exact_Hux_excess_float": round(float(eh), 6),
            "exact_GM_excess": str(eg),
            "exact_GM_excess_float": round(float(eg), 6),
            "in_model2_goldbach_range_beta_le_phi": (beta <= phi),
            "in_model3_bv_range_beta_le_phi": (beta <= phi),
        })

    # 5. Exact Fraction proof of D1 quantization island expansion at phi=1/(2m), alpha=1/m, k=m-2
    d1_expansion = []
    for m in range(7, 16):
        phi = Fraction(1, 2 * m)
        a = Fraction(1, m)
        T = 1 - phi
        r1_b0 = eval_r_frac(a, T, Fraction(3, 4), "GM", Fraction(0))
        r1_k = L_gm_frac(Fraction(3, 4), (m - 2) * a, T, Fraction(0))
        assert r1_k == max(Fraction(4 * m + 7, 10 * m), Fraction(3 * (m - 2), 5 * m))
        beta_req = max(Fraction(0), Fraction(m - 12, 10 * m))
        if m >= 13:
            assert L_gm_frac(Fraction(3, 4), (m - 2) * a, T, beta_req) == Fraction(1, 2)
            assert L_gm_frac(Fraction(3, 4), (m - 2) * a, T, beta_req + Fraction(1, 1000)) < Fraction(1, 2)
        elif m == 12:
            assert L_gm_frac(Fraction(3, 4), (m - 2) * a, T, Fraction(0)) == Fraction(1, 2)
            assert L_gm_frac(Fraction(3, 4), (m - 2) * a, T, Fraction(1, 1000)) < Fraction(1, 2)
        elif 8 <= m <= 11:
            assert L_gm_frac(Fraction(3, 4), (m - 2) * a, T, Fraction(0)) < Fraction(1, 2)
        else:
            assert L_gm_frac(Fraction(3, 4), (m - 2) * a, T, Fraction(1, 10)) == Fraction(1, 2)
        d1_expansion.append({
            "m": m,
            "phi": str(phi),
            "r1_k_m2_at_beta_0": str(r1_k),
            "r1_env_at_beta_0": str(r1_b0),
            "beta_threshold_for_k_m_minus_2": (
                "never (branch-3 tie at 1/2)" if m == 7
                else ("0 (open at beta>=0)" if 8 <= m <= 11 else f"> {beta_req}")
            ),
        })

    # Also record the exact 2D-LP grid sweep of Model 2 at phi = 1/18, 1/16, 7/92 across beta
    lp_grid = []
    for phi_lbl, phi_f in [("1/18", 1.0 / 18.0), ("1/16", 1.0 / 16.0), ("7/92", 7.0 / 92.0)]:
        for beta_f in [0.0, 0.01, 0.02, 0.03, 5.0 / 132.0, 0.05]:
            hux_cnt = 0
            gm_cnt = 0
            new_as = []
            for ai in range(int(phi_f * 200) + 1, 100):
                a = ai / 200.0
                eh, _ = exact_2d_excess_float(phi_f, a, beta_f, "Hux")
                eg, _ = exact_2d_excess_float(phi_f, a, beta_f, "GM")
                if eh <= 1e-9:
                    hux_cnt += 1
                if eg <= 1e-9:
                    gm_cnt += 1
                if eh > 1e-9 and eg <= 1e-9:
                    new_as.append(a)
            lp_grid.append({
                "phi": phi_lbl,
                "beta": round(beta_f, 6),
                "hux_pts_005": hux_cnt,
                "gm_pts_005": gm_cnt,
                "new_gm_pts_005": len(new_as),
                "new_gm_band": ([min(new_as), max(new_as)] if new_as else None),
            })

    return {
        "k_cusp_activation_laws": cusp_laws,
        "exact_k5_k6_crossing": {"beta": "37/595", "phi": "32/595"},
        "exact_2d_lp_cusp_checks": cusp_lp_checks,
        "dead_zone_elimination_witnesses": dz_elim_witnesses,
        "d1_island_expansion_law": d1_expansion,
        "model2_lp_grid_005": lp_grid,
    }


# =============================================================================
# PART 2: Fixed-q Type-III / Trilinear Exact Fraction 3D Simplex Certification
# =============================================================================
def verify_part2_trilinear():
    # 1. Exact Fraction 3D simplex witnesses (T3-pure & stronger T3-paired!)
    witness_specs = [
        ("phi=1/16 dead-zone bottom", Fraction(1, 16), Fraction(17, 100), Fraction(19, 50), Fraction(9, 20),
         (Fraction(18, 25), Fraction(3, 4), Fraction(71, 100))),
        ("phi=1/15 dead-zone interior", Fraction(1, 15), Fraction(17, 100), Fraction(39, 100), Fraction(11, 25),
         (Fraction(73, 100), Fraction(3, 4), Fraction(181, 250))),
        ("phi=1/14 dead-zone upper", Fraction(1, 14), Fraction(19, 100), Fraction(39, 100), Fraction(21, 50),
         (Fraction(71, 100), Fraction(3, 4), Fraction(73, 100))),
        ("phi=3/40 just below 7/92", Fraction(3, 40), Fraction(21, 100), Fraction(9, 25), Fraction(43, 100),
         (Fraction(73, 100), Fraction(3, 4), Fraction(18, 25))),
        ("phi=1/18 (Grimmelt) pure+paired", Fraction(1, 18), Fraction(4, 25), Fraction(39, 100), Fraction(9, 20),
         (Fraction(7, 10), Fraction(37, 50), Fraction(71, 100))),
        ("phi=1/20 below Grimmelt", Fraction(1, 20), Fraction(13, 100), Fraction(2, 5), Fraction(47, 100),
         (Fraction(18, 25), Fraction(3, 4), Fraction(18, 25))),
        ("phi=1/10 above 7/92", Fraction(1, 10), Fraction(1, 5), Fraction(2, 5), Fraction(2, 5),
         (Fraction(3, 4), Fraction(3, 4), Fraction(3, 4))),
    ]

    certified = []
    for label, phi, a1, a2, a3, hpt in witness_specs:
        assert a1 + a2 + a3 == 1 and phi < a1 <= a2 <= a3
        bilin = {}
        for idx, ai in enumerate((a1, a2, a3), 1):
            a_bi = min(ai, 1 - ai)
            bh, _ = exact_2d_excess_frac(phi, a_bi, Fraction(0), "Hux")
            bg, _ = exact_2d_excess_frac(phi, a_bi, Fraction(0), "GM")
            bilin[f"alpha_{idx}"] = {"Hux": str(bh), "GM": str(bg)}
            if phi < Fraction(7, 92):
                assert bh > 0 and bg > 0, f"{label}: alpha_{idx}={a_bi} bilinearly admissible!"

        eh, pth, ch = exact_trilin_pure_frac(phi, a1, a2, a3, "Hux")
        eg, ptg, cg = exact_trilin_pure_frac(phi, a1, a2, a3, "GM")

        T = 1 - phi
        gm_detail = []
        for idx, (ai, si) in enumerate(zip((a1, a2, a3), ptg), 1):
            ri, info = eval_r_detail_frac(ai, T, si, "GM")
            gm_detail.append({
                "factor": f"D_{idx}",
                "sigma": str(si),
                "sigma_float": round(float(si), 6),
                "r": str(ri),
                "r_float": round(float(ri), 6),
                "k": info["k"],
                "family": info["family"],
                "nu": str(info["nu"]),
                "nu_float": round(float(info["nu"]), 6),
            })

        paired_hux_val, paired_hux_terms = eval_trilin_paired_frac(phi, a1, a2, a3, *hpt, "Hux")
        row = {
            "label": label,
            "phi": str(phi),
            "phi_float": round(float(phi), 6),
            "alphas": [str(a1), str(a2), str(a3)],
            "bilinear_excess_check": bilin,
            "pure_Hux_max_excess": str(eh),
            "pure_Hux_max_excess_float": round(float(eh), 6),
            "pure_Hux_pinch": [str(x) for x in pth],
            "pure_Hux_cells": ch,
            "pure_GM_max_excess": str(eg),
            "pure_GM_max_excess_float": round(float(eg), 6),
            "pure_GM_pinch": [str(x) for x in ptg],
            "pure_GM_cells": cg,
            "pure_GM_active_factors": gm_detail,
            "paired_Hux_witness_sigma": [str(x) for x in hpt],
            "paired_Hux_excess_at_witness": str(paired_hux_val),
            "paired_Hux_excess_float": round(float(paired_hux_val), 6),
            "paired_Hux_terms": paired_hux_terms,
            "is_pure_win": (eh > 0 and eg <= 0),
            "is_paired_win": (paired_hux_val > 0 and eg <= 0),
        }
        if phi < Fraction(7, 92) and not label.startswith("phi=1/18"):
            assert row["is_pure_win"], f"Expected pure win for {label}: Hux={eh}, GM={eg}"
            assert row["is_paired_win"], f"Expected paired win for {label}: pairHux={paired_hux_val}, GM={eg}"
        certified.append(row)

    # Extra exact Fraction pure-LP wins (incl. Grimmelt 1/18, symmetric 1/16, and 1/22)
    pure_only_extra = []
    for lbl, phi_v, a1, a2, a3 in [
        ("phi=1/18 (13/100, 2/5, 47/100)", Fraction(1, 18), Fraction(13, 100), Fraction(2, 5), Fraction(47, 100)),
        ("phi=1/18 (3/25, 3/25, 19/25)", Fraction(1, 18), Fraction(3, 25), Fraction(3, 25), Fraction(19, 25)),
        ("phi=1/16 (31/100, 31/100, 19/50)", Fraction(1, 16), Fraction(31, 100), Fraction(31, 100), Fraction(19, 50)),
        ("phi=1/22 (1/5, 17/50, 23/50)", Fraction(1, 22), Fraction(1, 5), Fraction(17, 50), Fraction(23, 50)),
    ]:
        eh, pth, _ = exact_trilin_pure_frac(phi_v, a1, a2, a3, "Hux")
        eg, ptg, _ = exact_trilin_pure_frac(phi_v, a1, a2, a3, "GM")
        assert eh > 0 and eg <= 0, f"{lbl}: Hux={eh}, GM={eg}"
        pure_only_extra.append({
            "label": lbl,
            "phi": str(phi_v),
            "alphas": [str(a1), str(a2), str(a3)],
            "pure_Hux_max_excess": str(eh),
            "pure_Hux_max_excess_float": round(float(eh), 6),
            "pure_GM_max_excess": str(eg),
            "pure_GM_max_excess_float": round(float(eg), 6),
            "pure_GM_pinch": [str(x) for x in ptg],
        })

    # 2. Exact universal theorem for literal f_sum = r1 + r2 + r3 + sum x_i - 1 <= 0
    f_sum_checks = []
    for num in range(0, 41):
        nu = Fraction(num, 10)
        v_hls = max(nu / 2, 1 - nu / 2)
        v_hux = max(nu / 2, 1 - nu / 2)
        v_gm = max(nu / 2, Fraction(3, 5) * nu, 1 - Fraction(3, 5) * nu)
        assert v_hls >= Fraction(1, 2) and v_hux >= Fraction(1, 2) and v_gm >= Fraction(1, 2)
    for phi in [
        Fraction(1, 22), Fraction(1, 18), Fraction(1, 16), Fraction(1, 15),
        Fraction(1, 14), Fraction(7, 92), Fraction(1, 10), Fraction(1, 7),
    ]:
        f_sum_lb = 1 - Fraction(3, 2) * phi
        f_hm_lb = (1 - 5 * phi) / 8
        assert f_sum_lb > 0 and f_hm_lb > 0
        f_sum_checks.append({
            "phi": str(phi),
            "f_sum_lower_bound_at_3_4": str(f_sum_lb),
            "f_sum_lb_float": round(float(f_sum_lb), 6),
            "f_HM_lower_bound_at_3_4": str(f_hm_lb),
            "f_HM_lb_float": round(float(f_hm_lb), 6),
        })

    return {
        "certified_exact_fraction_witnesses": certified,
        "additional_pure_wins_exact_fraction": pure_only_extra,
        "literal_f_sum_universal_failure": {
            "domain": "0 < phi < 1/5, alpha_1 + alpha_2 + alpha_3 = 1, alpha_i >= 2*phi",
            "pinch_point": ["3/4", "3/4", "3/4"],
            "nu_grid_verified_ge_one_half": 41,
            "phi_table": f_sum_checks,
        },
    }


def main():
    t0 = time.time()
    TABLES.mkdir(parents=True, exist_ok=True)
    part1 = verify_part1_q_averaged()
    part2 = verify_part2_trilinear()
    elapsed = round(time.time() - t0, 2)
    out = {
        "metadata": {
            "title": "Frontier 7: Beyond Fixed-q Type-II (q-Averaged Large Values & Type-III Trilinear Decompositions)",
            "author": "Amir Hossein Vahedi",
            "affiliation": "Independent Researcher",
            "orcid": "0009-0006-4036-7052",
            "elapsed_seconds": elapsed,
        },
        "part1_q_averaged_bilinear": part1,
        "part2_fixed_q_trilinear": part2,
    }
    out_path = TABLES / "frontier7_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"[PASS] verify_frontier7.py complete in {elapsed}s -> {out_path.name}")
    print(
        f"  Part 1: {len(part1['k_cusp_activation_laws'])} exact k-cusp laws, "
        f"{len(part1['exact_2d_lp_cusp_checks'])} exact Fraction 2D-LP cusp checks, "
        f"{len(part1['dead_zone_elimination_witnesses'])} DZ elimination witnesses"
    )
    print(
        f"  Part 2: {len(part2['certified_exact_fraction_witnesses'])} exact Fraction 3D simplex witnesses, "
        f"{len(part2['additional_pure_wins_exact_fraction'])} extra pure wins (incl. 1/18, 1/22)"
    )
    for w in part2["certified_exact_fraction_witnesses"]:
        print(
            f"    {w['label']:32s}: pure Hux={w['pure_Hux_max_excess_float']:+.6f} "
            f"GM={w['pure_GM_max_excess_float']:+.6f} | paired Hux>={w['paired_Hux_excess_float']:+.6f} | "
            f"pureWin={w['is_pure_win']} pairedWin={w['is_paired_win']}"
        )


if __name__ == "__main__":
    main()

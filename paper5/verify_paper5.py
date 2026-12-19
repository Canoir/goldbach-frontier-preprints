#!/usr/bin/env python3
"""
Frontier 5: Exact Structure of H_sup(theta) cap R^k (k >= 8) on [4/9, 5/11)
and Breaking theta = 4/9 (to theta = 9/20 = 0.4500) in the Anchored Ford-Maynard Sieve

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Self-contained verification script using pure Python 3 stdlib + self-compiling
g++ -O3 -std=c++17 interval-arithmetic quadrature kernel (ZERO Monte Carlo for
all certified lower and upper bounds on C^-(>= 1/2, theta, 1 - 2*theta)).
Writes: tables/frontier5_results.json
"""

import sys

sys.dont_write_bytecode = True

import json  # noqa: E402
import math  # noqa: E402
import random  # noqa: E402
import subprocess  # noqa: E402
import tempfile  # noqa: E402
import time  # noqa: E402
from fractions import Fraction  # noqa: E402
from itertools import combinations  # noqa: E402
from pathlib import Path  # noqa: E402

BASE = Path(__file__).resolve().parent
TABLES = BASE / "tables"


# ---------------------------------------------------------------------------
# Helpers: subset avoidance & exact rational two-phase simplex (with duals)
# ---------------------------------------------------------------------------


def avoids_interval_subsums(xs, theta: float) -> bool:
    """Return True iff no proper nonempty subset sum of xs lies in [theta, 1 - theta]."""
    hi = 1.0 - theta
    dp = [0.0]
    full = (1 << len(xs)) - 1
    for i, v in enumerate(xs):
        n_cur = len(dp)
        for m in range(n_cur):
            s = dp[m] + v
            mask = m | (1 << i)
            if mask != full and theta <= s <= hi:
                return False
            dp.append(s)
    return True


def avoids_interval_subsums_exact(xs, theta: Fraction) -> bool:
    """Exact Fraction check that no proper nonempty subsum lies in [theta, 1 - theta]."""
    hi = Fraction(1) - theta
    dp = [Fraction(0)]
    full = (1 << len(xs)) - 1
    for i, v in enumerate(xs):
        n_cur = len(dp)
        for m in range(n_cur):
            s = dp[m] + v
            mask = m | (1 << i)
            if mask != full and theta <= s <= hi:
                return False
            dp.append(s)
    return True


def frac_simplex_min_with_dual(c, A, b):
    """
    Exact Fraction two-phase simplex for min c^T z s.t. A z = b, z >= 0.
    Returns (opt_val, primal_z, dual_y) with independent verification of
    primal feasibility, dual feasibility (y^T A <= c^T), and strong duality.
    """
    m = len(A)
    n = len(c)
    zero = Fraction(0)
    one = Fraction(1)

    row_sign = [one if b[i] >= 0 else -one for i in range(m)]
    A_s = [[row_sign[i] * Fraction(A[i][j]) for j in range(n)] for i in range(m)]
    b_s = [row_sign[i] * Fraction(b[i]) for i in range(m)]

    tab = []
    basis = []
    for i in range(m):
        row = list(A_s[i]) + [zero] * m + [b_s[i]]
        row[n + i] = one
        tab.append(row)
        basis.append(n + i)
    obj = [zero] * (n + m + 1)
    for i in range(m):
        for j in range(n + m + 1):
            obj[j] -= tab[i][j]
    for i in range(m):
        obj[n + i] = zero
    tab.append(obj)

    def run_simplex(t, bas, n_vars):
        while True:
            enter = -1
            for j in range(n_vars):
                if t[m][j] < 0:
                    enter = j
                    break
            if enter == -1:
                return True
            leave = -1
            best = None
            for i in range(m):
                a = t[i][enter]
                if a > 0:
                    r = t[i][n_vars] / a
                    if best is None or r < best or (r == best and bas[i] < bas[leave]):
                        best = r
                        leave = i
            if leave == -1:
                return False
            piv = t[leave][enter]
            rl = [v / piv for v in t[leave]]
            t[leave] = rl
            for i in range(m + 1):
                if i == leave:
                    continue
                fac = t[i][enter]
                if fac != 0:
                    ri = t[i]
                    for j in range(n_vars + 1):
                        ri[j] -= fac * rl[j]
            bas[leave] = enter

    assert run_simplex(tab, basis, n + m)
    if tab[m][n + m] < 0:
        return None, None, None

    for i in range(m):
        if basis[i] >= n:
            for j in range(n):
                if tab[i][j] != 0:
                    piv = tab[i][j]
                    ri = [v / piv for v in tab[i]]
                    tab[i] = ri
                    for r in range(m + 1):
                        if r == i:
                            continue
                        fac = tab[r][j]
                        if fac != 0:
                            rr = tab[r]
                            for q in range(n + m + 1):
                                rr[q] -= fac * ri[q]
                    basis[i] = j
                    break

    c_f = [Fraction(v) for v in c]
    obj2 = list(c_f) + [zero] * (m + 1)
    for i in range(m):
        bi = basis[i]
        if bi < n and obj2[bi] != 0:
            fac = obj2[bi]
            ri = tab[i]
            for j in range(n + m + 1):
                obj2[j] -= fac * ri[j]
    tab[m] = obj2

    while True:
        enter = -1
        for j in range(n):
            if tab[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best = None
        for i in range(m):
            a = tab[i][enter]
            if a > 0:
                r = tab[i][n + m] / a
                if best is None or r < best or (r == best and basis[i] < basis[leave]):
                    best = r
                    leave = i
        if leave == -1:
            return None, None, None
        piv = tab[leave][enter]
        rl = [v / piv for v in tab[leave]]
        tab[leave] = rl
        for i in range(m + 1):
            if i == leave:
                continue
            fac = tab[i][enter]
            if fac != 0:
                ri = tab[i]
                for j in range(n + m + 1):
                    ri[j] -= fac * rl[j]
        basis[leave] = enter

    sol = [zero] * n
    for i in range(m):
        if basis[i] < n:
            sol[basis[i]] = tab[i][n + m]
    opt = -tab[m][n + m]
    dual = [-row_sign[i] * tab[m][n + i] for i in range(m)]

    assert all(z >= 0 for z in sol)
    for i in range(m):
        assert sum(Fraction(A[i][j]) * sol[j] for j in range(n)) == Fraction(b[i])
    assert sum(c_f[j] * sol[j] for j in range(n)) == opt
    for j in range(n):
        assert sum(dual[i] * Fraction(A[i][j]) for i in range(m)) <= c_f[j]
    assert sum(dual[i] * Fraction(b[i]) for i in range(m)) == opt
    return opt, sol, dual


# ---------------------------------------------------------------------------
# Part 1: Exact structure of H_sup(theta) cap R^k for k >= 8 on [4/9, 5/11)
# ---------------------------------------------------------------------------


def part1_polytope_structure():
    threshold_table = []
    for k in range(2, 12):
        m = k // 2
        th_k = Fraction(m, 2 * m + 1)
        nu_k = Fraction(1) - 2 * th_k
        if k % 2 == 0:
            wit = [Fraction(1, 2 * m + 1)] * (2 * m - 1) + [Fraction(2, 2 * m + 1)]
        else:
            wit = [Fraction(1, 2 * m + 1)] * (2 * m + 1)
        assert sum(wit) == 1
        assert not avoids_interval_subsums_exact(wit, th_k)
        th_plus = th_k + Fraction(1, 10000)
        assert th_plus < Fraction(1, 2)
        assert min(wit) > Fraction(1) - 2 * th_plus
        assert avoids_interval_subsums_exact(wit, th_plus)
        assert m * nu_k == th_k
        assert Fraction(m, k) <= Fraction(1, 2)
        threshold_table.append(
            {
                "k": k,
                "theta_k": str(th_k),
                "theta_k_float": float(th_k),
                "witness_sum_check": str(sum(wit)),
                "witness_min": str(min(wit)),
                "witness_max": str(max(wit)),
                "witness_strictly_interior_above_theta_k": True,
            }
        )

    fours = list(combinations(range(8), 4))
    comp = {S: tuple(i for i in range(8) if i not in S) for S in fours}
    pairs = [S for S in fours if 0 in S]
    dom_below = {S: [T for T in fours if T != S and all(t <= s for t, s in zip(T, S))] for S in fours}
    dom_above = {S: [T for T in fours if T != S and all(t >= s for t, s in zip(T, S))] for S in fours}
    ideals = []
    assign = {}

    def set_val(S, v):
        changed = []
        stack = [(S, v)]
        while stack:
            U, val = stack.pop()
            if U in assign:
                if assign[U] != val:
                    for key in changed:
                        del assign[key]
                    return None
                continue
            assign[U] = val
            changed.append(U)
            stack.append((comp[U], 1 - val))
            if val == 0:
                for T in dom_below[U]:
                    stack.append((T, 0))
            else:
                for T in dom_above[U]:
                    stack.append((T, 1))
        return changed

    def bt():
        for S in pairs:
            if S not in assign:
                for v in (0, 1):
                    ch = set_val(S, v)
                    if ch is not None:
                        bt()
                        for key in ch:
                            del assign[key]
                return
        low = [S for S in fours if assign[S] == 0]
        max_low = [S for S in low if not any(T != S and all(s <= t for s, t in zip(S, T)) for T in low)]
        ideals.append((low, max_low))

    bt()
    assert len(ideals) == 72

    ideal_results = []
    for idx, (low, max_low) in enumerate(ideals):
        ineqs = []
        c3 = [0] * 8
        for j in (5, 6, 7):
            for m in range(j + 1):
                c3[m] += 1
        ineqs.append(([-7] + c3, Fraction(1, 9)))
        for S in max_low:
            c4 = [0] * 8
            for j in S:
                for m in range(j + 1):
                    c4[m] += 1
            ineqs.append(([-9] + c4, Fraction(0)))
        n_sl = len(ineqs)
        nv = 9 + n_sl
        A = [[-16] + [9 - m for m in range(1, 9)] + [0] * n_sl]
        b = [Fraction(1, 9)]
        for r, (row, rhs) in enumerate(ineqs):
            sl = [0] * n_sl
            sl[r] = 1
            A.append(row + sl)
            b.append(rhs)
        c = [1] + [0] * (nv - 1)
        u_opt, z_opt, _ = frac_simplex_min_with_dual(c, A, b)
        assert u_opt is not None
        th_opt = Fraction(4, 9) + u_opt
        xs = []
        cur = Fraction(1) - 2 * th_opt
        for j in range(8):
            cur += z_opt[1 + j]
            xs.append(cur)
        assert sum(xs) == 1 and xs[0] >= Fraction(1) - 2 * th_opt
        assert all(xs[j] <= xs[j + 1] for j in range(7))
        assert xs[5] + xs[6] + xs[7] <= th_opt
        for S in low:
            assert sum(xs[j] for j in S) <= th_opt
        ideal_results.append(
            {
                "ideal_idx": idx,
                "max_low_0indexed": [list(S) for S in max_low],
                "min_theta_exact": str(th_opt),
                "min_theta_float": float(th_opt),
                "optimal_x_exact": [str(v) for v in xs],
                "dual_verified": True,
            }
        )

    ideal_results.sort(key=lambda r: Fraction(r["min_theta_exact"]))
    assert ideal_results[0]["max_low_0indexed"] == [[3, 4, 5, 6]]
    assert Fraction(ideal_results[0]["min_theta_exact"]) == Fraction(4, 9)
    assert Fraction(ideal_results[1]["min_theta_exact"]) == Fraction(6, 13)
    assert Fraction(ideal_results[1]["min_theta_exact"]) > Fraction(5, 11)
    all_others_ge_6_13 = all(Fraction(r["min_theta_exact"]) >= Fraction(6, 13) for r in ideal_results[1:])
    assert all_others_ge_6_13

    w8 = [Fraction(1, 9)] * 7 + [Fraction(2, 9)]
    w9 = [Fraction(1, 9)] * 9
    for th in [
        Fraction(4, 9) + Fraction(1, 1000),
        Fraction(449, 1000),
        Fraction(9, 20),
        Fraction(5, 11) - Fraction(1, 1000),
    ]:
        nu = Fraction(1) - 2 * th
        assert avoids_interval_subsums_exact(w8, th) and min(w8) > nu
        assert avoids_interval_subsums_exact(w9, th) and min(w9) > nu
        assert w8[3] + w8[4] + w8[5] + w8[6] < th and w8[5] + w8[6] + w8[7] < th
        assert w9[5] + w9[6] + w9[7] + w9[8] < th

    return {
        "general_threshold_table_k2_to_k11": threshold_table,
        "k8_total_self_dual_4subset_ideals": len(ideals),
        "k8_unique_feasible_ideal_on_4_9_to_5_11": ideal_results[0],
        "k8_second_smallest_ideal_threshold": ideal_results[1]["min_theta_exact"],
        "k8_all_71_other_ideals_ge_6_13_dual_verified": all_others_ge_6_13,
        "k8_top_10_ideals": ideal_results[:10],
        "k8_polytope_description": "nu <= x1 <= ... <= x8, sum x_j = 1, x4+x5+x6+x7 < theta, x6+x7+x8 < theta",
        "k9_polytope_description": "nu <= x1 <= ... <= x9, sum x_j = 1, x6+x7+x8+x9 < theta",
        "k10_plus_empty_on_0_to_5_11": True,
    }


# ---------------------------------------------------------------------------
# Part 2: Exact rational admissibility certificates & spot-checks
# ---------------------------------------------------------------------------


def eval_p2_py(name: str, x: float, y: float, theta: float) -> float:
    nu = 1.0 - 2.0 * theta
    s = x + y
    if name in ("g32", "two_slope_dom"):
        return 1.0 - 1.5 * s
    if name == "shifted_lin":
        L = 3.0 / (2.0 - 10.0 * nu)
        return 1.0 - L * (s - 2.0 * nu)
    if name == "lin_M9":
        return min(1.0, 4.0 - 9.0 * s)
    if name == "2step_lin":
        c1 = 0.5 - 0.75 * theta
        c2 = 2.0 * (1.0 - theta) / 3.0
        s_mid = (3.0 - theta) / 6.0
        K = 2.0 / (7.0 * theta - 3.0)
        if s < c2:
            return 1.0
        if (x if x < y else y) < c1:
            v = 1.0 / 3.0 + K * (s_mid - s)
            return 1.0 if v > 1.0 else (0.0 if v < 0.0 else v)
        return 0.0
    if name == "AB_0_7":
        return min(1.0, 3.2 - 7.0 * (x * x + 8.0 * x * y + y * y))
    if name in ("AB_m05_75", "AB_m05_75_g4"):
        return min(1.0, 3.2 + 0.5 * s - 7.5 * (x * x + 8.0 * x * y + y * y))
    raise ValueError(name)


def part2_algebraic_admissibility():
    ab_certs = []
    for label, a, b in [("AB_0_7", Fraction(0), Fraction(7)), ("AB_m05_75", Fraction(-1, 2), Fraction(15, 2))]:
        def f_t1(S):
            Q = Fraction(3, 2) + 5 * S - Fraction(35, 6) * S * S
            return Fraction(2, 5) + a * (S - Fraction(3, 5)) + b * (Fraction(12, 5) - Q)

        v_lo = f_t1(Fraction(3, 10))
        v_hi = f_t1(Fraction(9, 20))
        assert v_lo < 0 and v_hi < 0
        R_lb = min(20 * Fraction(1, 10) - 72 * Fraction(1, 100), 20 * Fraction(1, 9) - 72 * Fraction(1, 81))
        assert R_lb == Fraction(32, 25)
        t2_ub = Fraction(1, 5) + a * (Fraction(6, 5) - Fraction(27, 20)) - b * (R_lb - Fraction(6, 5))  # x5 < th - nu <= 7/20 => 1 + x5 < 27/20
        assert t2_ub < 0
        s_ext = Fraction(2, 10) if a < 0 else Fraction(9, 20)
        p2_glb = Fraction(2, 5) + a * (Fraction(2, 5) - s_ext) + b * (Fraction(2, 5) - Fraction(5, 2) * Fraction(9, 20) ** 2)
        ab_certs.append(
            {
                "name": label,
                "a": str(a),
                "b": str(b),
                "domain_theta": "(2/5, 9/20]",
                "k5_t1_convex_max_endpoints": [str(v_lo), str(v_hi)],
                "k5_t2_R_lb": str(R_lb),
                "k5_t2_upper_bound": str(t2_ub),
                "global_p2_lb_on_domain": str(p2_glb),
                "global_p2_lb_float": float(p2_glb),
            }
        )

    # Single-parameter quadratic g_alpha^{(2)} k=6 obstruction (alpha >= 15/4 forced by k=5, (1/5)^5)
    x6_q = [Fraction(139, 1000), Fraction(140, 1000), Fraction(141, 1000), Fraction(148, 1000), Fraction(149, 1000), Fraction(283, 1000)]
    th_q = Fraction(4435, 10000)
    assert sum(x6_q) == 1 and min(x6_q) >= 1 - 2 * th_q
    assert avoids_interval_subsums_exact(x6_q, th_q)
    alpha_min = Fraction(15, 4)
    val_q6 = Fraction(1 - 6)
    for i in range(6):
        for j in range(i + 1, 6):
            s2 = x6_q[i] + x6_q[j]
            if s2 < th_q:
                val_q6 += 1 - alpha_min * s2 * s2
            for l in range(j + 1, 6):
                s3 = s2 + x6_q[l]
                if s3 < th_q:
                    val_q6 -= 1 - alpha_min * s3 * s3
    assert val_q6 > 0

    shifted_lin_checks = []
    for th in [Fraction(41, 100), Fraction(4435, 10000), Fraction(4, 9), Fraction(9, 20), Fraction(5, 11) - Fraction(1, 1000)]:
        nu = Fraction(1) - 2 * th
        L = Fraction(3) / (Fraction(2) - 10 * nu)
        assert L > Fraction(11, 4)
        assert L > Fraction(2) / (Fraction(3) - 5 * th)
        assert L > Fraction(1) / (Fraction(14) - 30 * th)
        assert Fraction(1) - L * (th - 2 * nu) == Fraction(1, 4)
        shifted_lin_checks.append({"theta": str(th), "L": str(L), "L_float": float(L), "p2_at_theta": "1/4"})

    two_step_checks = []
    for th in [Fraction(4435, 10000), Fraction(4, 9), Fraction(448, 1000), Fraction(449, 1000), Fraction(9, 20), Fraction(5, 11) - Fraction(1, 1000)]:
        nu = Fraction(1) - 2 * th
        c1 = Fraction(1, 2) - Fraction(3, 4) * th
        c2 = Fraction(2, 3) * (Fraction(1) - th)
        cb = (Fraction(3) - 5 * th) / 2
        s_mid = (Fraction(3) - th) / 6
        K = Fraction(2) / (7 * th - 3)
        assert c1 < (Fraction(1) - th) / 3
        assert cb > c2
        assert 4 * nu > cb
        assert 3 * s_mid < 4 - 6 * th
        assert Fraction(1, 3) + K * (s_mid - th) == 0
        two_step_checks.append({"theta": str(th), "c1": str(c1), "c2": str(c2), "cb": str(cb), "s_mid": str(s_mid), "K": str(K)})

    r4_lemma = {
        "weight": "g4(y) = (1/3) * 1_{|y|_1 < theta}",
        "domain_theta": "(4/9, 5/11)",
        "k5_m4_ub": "-7 + 6 + 1/3 = -2/3 < 0",
        "k6_Q0_ub": "-5 + 15 - 10 + 0 = 0",
        "k6_Q1_to_3_ub": "-5 + 14 - 10 + 3/3 = 0 (since (5,6) not in P)",
        "k6_Q4_to_5_ub": "-5 + 13 - 10 + 5/3 = -1/3 < 0 (since (4,6),(5,6) not in P)",
        "k7_ub": "1 - 7 + 21 - (35 - q) + q/3 = (4/3)q - 20 <= 0 (since q <= C(6,4) = 15)",
        "k8_ub": "1 - 8 + 28 - 56 + 35/3 = -70/3 < 0",
        "k9_ub": "1 - 9 + 36 - 84 + 126/3 = -14 < 0",
    }

    x6_ts = [Fraction(139, 1000), Fraction(140, 1000), Fraction(141, 1000), Fraction(142, 1000), Fraction(161, 1000), Fraction(277, 1000)]
    th_49 = Fraction(4, 9)
    assert sum(x6_ts) == 1 and min(x6_ts) > 1 - 2 * th_49 and avoids_interval_subsums_exact(x6_ts, th_49)
    s_T_x6 = sum(
        x6_ts[i] + x6_ts[j] + x6_ts[l]
        for i in range(6)
        for j in range(i + 1, 6)
        for l in range(j + 1, 6)
        if x6_ts[i] + x6_ts[j] + x6_ts[l] < th_49
    )
    assert s_T_x6 == Fraction(2169, 500)
    l3_ratio_ts = Fraction(5) / s_T_x6
    assert l3_ratio_ts == Fraction(2500, 2169)
    assert l3_ratio_ts * Fraction(3, 2) == Fraction(1250, 723)
    two_slope_summary = {
        "k5_T0_forces": "lambda_2 >= 3/2",
        "k4a_forces": "lambda_3 <= 2 * lambda_2",
        "k7_forces": "lambda_3 <= 4/3 + (2/5) * lambda_2 (at lambda_2=3/2: lambda_3 <= 29/15)",
        "k6_exact_witness_at_4_9": [str(v) for v in x6_ts],
        "k6_witness_sum_T": str(s_T_x6),
        "k6_necessary_bound_at_4_9": "lambda_3 <= (2500/2169) * lambda_2 (at lambda_2=3/2: lambda_3 <= 1250/723 = 1.728907...)",
        "k6_sufficient_from_sum_T_lt_10theta": "lambda_3 <= lambda_2 / (2 * theta) (at theta=4/9, lambda_2=3/2: 27/16 = 1.6875)",
        "k5_Tge1_at_l2_3_2_forces": "lambda_3 <= 3/2 + 1/(2*theta) (at theta=4/9: 21/8 = 2.625)",
        "dominance_for_nogo_at_4_9": (
            "Every admissible (lambda_2, lambda_3) satisfies lambda_2 >= 3/2 and "
            "lambda_3 <= (2500/2169)*lambda_2, so 2*lambda_2 - lambda_3 >= (1838/2169)*lambda_2 >= 919/723, "
            "minimized at (3/2, 1250/723)"
        ),
    }

    rng = random.Random(20261205)
    spotchecks = {}
    for wname, th in [
        ("g32", 0.4435),
        ("shifted_lin", 4.0 / 9.0),
        ("lin_M9", 4.0 / 9.0),
        ("lin_M9", 0.4480),
        ("2step_lin", 0.4490),
        ("AB_0_7", 0.4500),
        ("AB_m05_75", 0.4500),
        ("AB_m05_75_g4", 0.4500),
    ]:
        nu = 1.0 - 2.0 * th
        g4 = (1.0 / 3.0) if wname == "AB_m05_75_g4" else 0.0
        K = 9 if th > 4.0 / 9.0 else 7
        max_seen = -1e9
        checked_total = 0
        per_k = {}
        for k in range(2, K + 1):
            rem = 1.0 - k * nu
            if rem <= 1e-12:
                continue
            cands = [[1.0 / k] * k, sorted([nu] * (k - 1) + [1.0 - (k - 1) * nu])]
            if k >= 4:
                cands.append(sorted([nu] * (k - 2) + [(1.0 - (k - 2) * nu) / 2.0] * 2))
            if k == 5:
                cands.append([5.0 / 27.0] * 4 + [7.0 / 27.0])
                cands.append([1.0 / 9.0] + [2.0 / 9.0] * 4)
                cands.append([nu, nu, 2 * nu, 2 * nu, 1 - 6 * nu])
                for _ in range(2500):
                    x0 = rng.uniform(nu, 0.20)
                    x1 = rng.uniform(x0, 0.22)
                    x2 = rng.uniform(x1, 0.25)
                    x3 = rng.uniform(x2, 0.29)
                    x4 = 1.0 - (x0 + x1 + x2 + x3)
                    if x4 >= x3:
                        cands.append([x0, x1, x2, x3, x4])
            if k in (8, 9):
                cands.append([1.0 / 9.0] * 7 + [2.0 / 9.0] if k == 8 else [1.0 / 9.0] * 9)
                eps = min(0.008, th - 4.0 / 9.0)
                for _ in range(1000):
                    xs = [1.0 / 9.0 + rng.uniform(-eps, eps) for _ in range(k - 1)]
                    xs.append(1.0 - sum(xs))
                    xs.sort()
                    if xs[0] >= nu:
                        cands.append(xs)
            n_s = 1200 if k <= 6 else 400
            for _ in range(n_s):
                cuts = sorted(rng.random() for _ in range(k - 1))
                parts = [cuts[0]] + [cuts[j] - cuts[j - 1] for j in range(1, k - 1)] + [1.0 - cuts[-1]]
                cands.append(sorted(nu + rem * p for p in parts))
            cnt = 0
            mx_k = -1e9
            for xs in cands:
                if not avoids_interval_subsums(xs, th):
                    continue
                cnt += 1
                sm = [x for x in xs if x < th]
                m = len(sm)
                val = 1.0 - m
                for i in range(m):
                    for j in range(i + 1, m):
                        s2 = sm[i] + sm[j]
                        if s2 < th:
                            val += eval_p2_py(wname, sm[i], sm[j], th)
                            for l in range(j + 1, m):
                                s3 = s2 + sm[l]
                                if s3 < th:
                                    val -= (1.0 - 1.5 * s3) if wname == "g32" else 1.0
                                    if g4:
                                        for r in range(l + 1, m):
                                            if s3 + sm[r] < th:
                                                val += g4
                assert val <= 1e-11, f"Violation {wname} th={th} k={k} val={val} xs={xs}"
                if val > mx_k:
                    mx_k = val
            if cnt:
                per_k[f"k={k}"] = {"checked": cnt, "max_1_star_g": round(mx_k, 8)}
                checked_total += cnt
                if mx_k > max_seen:
                    max_seen = mx_k
        spotchecks[f"{wname}@{th:.4f}"] = {"total_feasible_checked": checked_total, "max_1_star_g": round(max_seen, 8), "per_k": per_k}

    return {
        "AB_exact_rational_certificates": ab_certs,
        "single_param_quadratic_k6_counterexample": {
            "alpha_min": str(alpha_min),
            "theta": str(th_q),
            "x_feasible": [str(v) for v in x6_q],
            "exact_1_star_g": str(val_q6),
            "exact_1_star_g_float": float(val_q6),
        },
        "shifted_lin_exact_rational_checks": shifted_lin_checks,
        "two_step_lin_exact_rational_checks": two_step_checks,
        "r4_augmentation_lemma": r4_lemma,
        "two_slope_admissibility_summary": two_slope_summary,
        "diagnostic_spotchecks": spotchecks,
    }


# ---------------------------------------------------------------------------
# Part 3 & 4: Self-compiling C++17 deterministic outer-interval kernel
# ---------------------------------------------------------------------------

CPP_KERNEL_SRC = r"""
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>

struct WeightCfg {
    int id;
    double th, nu, hi_t;
    double L, c1, c2, s_mid, K, a, b, c0, g4, p2_glb;
    bool p3_is_one;
    double l3;
    bool sign_nonneg;
};

static inline double clip01(double v) {
    return v < 0.0 ? 0.0 : (v > 1.0 ? 1.0 : v);
}

static inline void p2_interval(const WeightCfg& w, double u1, double v1, double u2, double v2, double& lo, double& hi) {
    double s_lo = u1 + u2;
    double s_hi = v1 + v2;
    switch (w.id) {
        case 0:
        case 1:
            lo = 1.0 - 1.5 * s_hi;
            hi = 1.0 - 1.5 * s_lo;
            break;
        case 2:
            lo = 1.0 - w.L * (s_hi - 2.0 * w.nu);
            hi = 1.0 - w.L * (s_lo - 2.0 * w.nu);
            break;
        case 3:
            lo = std::min(1.0, 4.0 - 9.0 * s_hi);
            hi = std::min(1.0, 4.0 - 9.0 * s_lo);
            break;
        case 4: {
            double m_lo = std::min(u1, u2);
            double m_hi = std::min(v1, v2);
            hi = (s_lo < w.c2) ? 1.0 : ((m_lo < w.c1) ? clip01(1.0 / 3.0 + w.K * (w.s_mid - s_lo)) : 0.0);
            lo = (s_hi < w.c2) ? 1.0 : ((m_hi < w.c1) ? clip01(1.0 / 3.0 + w.K * (w.s_mid - s_hi)) : 0.0);
            break;
        }
        case 5:
        case 6:
        case 7: {
            double q_lo = u1 * u1 + 8.0 * u1 * u2 + u2 * u2;
            double q_hi = v1 * v1 + 8.0 * v1 * v2 + v2 * v2;
            double ax_lo = (w.a >= 0.0) ? (w.a * s_lo) : (w.a * s_hi);
            double ax_hi = (w.a >= 0.0) ? (w.a * s_hi) : (w.a * s_lo);
            lo = std::min(1.0, w.c0 - ax_hi - w.b * q_hi);
            hi = std::min(1.0, w.c0 - ax_lo - w.b * q_lo);
            break;
        }
        default: // 8 = optimistic_step_04
            lo = (s_hi < 0.4) ? 1.0 : 0.0;
            hi = (s_lo < 0.4) ? 1.0 : 0.0;
            break;
    }
}

static inline WeightCfg make_cfg(int id, double th) {
    WeightCfg w{};
    w.id = id;
    w.th = th;
    w.nu = 1.0 - 2.0 * th;
    w.hi_t = 1.0 - th;
    w.g4 = 0.0;
    w.p3_is_one = true;
    w.l3 = 0.0;
    w.sign_nonneg = true;
    if (id == 0) {
        w.p3_is_one = false; w.l3 = 1.5; w.p2_glb = 1.0 - 1.5 * th;
    } else if (id == 1) {
        w.p3_is_one = false; w.l3 = 1250.0 / 723.0; w.p2_glb = 1.0 - 1.5 * th;
    } else if (id == 2) {
        w.L = 3.0 / (2.0 - 10.0 * w.nu); w.p2_glb = 0.25;
    } else if (id == 3) {
        w.p2_glb = std::min(1.0, 4.0 - 9.0 * th); w.sign_nonneg = (th <= 4.0 / 9.0 + 1e-12);
    } else if (id == 4) {
        w.c1 = 0.5 - 0.75 * th;
        w.c2 = 2.0 * (1.0 - th) / 3.0;
        w.s_mid = (3.0 - th) / 6.0;
        w.K = 2.0 / (7.0 * th - 3.0);
        w.p2_glb = 0.0;
    } else if (id == 5) {
        w.a = 0.0; w.b = 7.0; w.c0 = 0.4 + 0.4 * w.a + 0.4 * w.b; w.sign_nonneg = false;
        w.p2_glb = std::min(1.0, w.c0 - w.b * 2.5 * th * th);
    } else if (id == 6 || id == 7) {
        w.a = -0.5; w.b = 7.5; w.c0 = 0.4 + 0.4 * w.a + 0.4 * w.b; w.sign_nonneg = false;
        w.g4 = (id == 7) ? (1.0 / 3.0) : 0.0;
        w.p2_glb = std::min(1.0, w.c0 - w.a * (2.0 * w.nu) - w.b * 2.5 * th * th);
    } else {
        w.p2_glb = 0.0;
    }
    return w;
}

static void i3a_bounds(double th, int n, double& lb_out, double& ub_out) {
    double nu = 1.0 - 2.0 * th;
    double hi_t = 1.0 - th;
    double cc = 0.5 * hi_t;
    auto run_seg = [&](double a, double b, bool left, double& lb, double& ub) {
        if (b <= a) return;
        double h = (b - a) / n;
        for (int i = 0; i < n; ++i) {
            double u = a + i * h;
            double v = (i == n - 1) ? b : (a + (i + 1) * h);
            double dw = v - u;
            double du = u * (1.0 - u);
            double dv = v * (1.0 - v);
            double r_lo = left ? (th / (hi_t - u)) : ((1.0 - 2.0 * v) / v);
            double r_hi = left ? (th / (hi_t - v)) : ((1.0 - 2.0 * u) / u);
            if (r_lo > 1.0) lb += (2.0 / dv) * std::log(r_lo) * dw;
            if (r_hi > 1.0) ub += (2.0 / du) * std::log(r_hi) * dw;
        }
    };
    lb_out = 0.0; ub_out = 0.0;
    if (nu < cc && cc < 1.0 / 3.0) {
        run_seg(nu, cc, true, lb_out, ub_out);
        run_seg(cc, 1.0 / 3.0, false, lb_out, ub_out);
    } else {
        run_seg(nu, 1.0 / 3.0, false, lb_out, ub_out);
    }
}

static void i3b_eval_box(const WeightCfg& w, double u1, double v1, double u2, double v2, int depth, int max_d, double thr, double& lb_acc, double& ub_acc) {
    if (u2 < u1) u2 = u1;
    if (v1 > v2) v1 = v2;
    if (v2 > w.th - u1) v2 = w.th - u1;
    if (v1 > w.th - u2) v1 = w.th - u2;
    if (u1 >= v1 - 1e-15 || u2 >= v2 - 1e-15 || u1 + u2 >= w.th - 1e-15) return;
    double area = (v1 - u1) * (v2 - u2);
    bool fin = (v1 <= u2 + 1e-15) && (v1 + v2 <= w.th + 1e-15);
    double plo, phi;
    p2_interval(w, u1, v1, u2, v2, plo, phi);
    double num_hi = std::max(0.0, 1.0 - plo);
    double num_lo = std::max(0.0, 1.0 - phi);
    double s_hi = std::min(w.th, v1 + v2);
    double s_lo = u1 + u2;
    double den_lo = u1 * u2 * std::max(1e-15, 1.0 - s_hi);
    double den_hi = v1 * v2 * std::max(1e-15, 1.0 - s_lo);
    double ub = num_hi * area / den_lo;
    double lb = fin ? (num_lo * area / den_hi) : 0.0;
    if (depth < max_d && (ub - lb) > thr) {
        if ((v1 - u1) >= (v2 - u2)) {
            double mid = 0.5 * (u1 + v1);
            i3b_eval_box(w, u1, mid, u2, v2, depth + 1, max_d, thr, lb_acc, ub_acc);
            i3b_eval_box(w, mid, v1, u2, v2, depth + 1, max_d, thr, lb_acc, ub_acc);
        } else {
            double mid = 0.5 * (u2 + v2);
            i3b_eval_box(w, u1, v1, u2, mid, depth + 1, max_d, thr, lb_acc, ub_acc);
            i3b_eval_box(w, u1, v1, mid, v2, depth + 1, max_d, thr, lb_acc, ub_acc);
        }
        return;
    }
    lb_acc += lb;
    ub_acc += ub;
}

static void i3b_bounds(const WeightCfg& w, int n_base, int max_d, double thr, double& lb_out, double& ub_out) {
    lb_out = 0.0; ub_out = 0.0;
    if (2.0 * w.nu >= w.th) return;
    double dx1 = (0.5 * w.th - w.nu) / n_base;
    for (int i = 0; i < n_base; ++i) {
        double u1 = w.nu + i * dx1;
        double v1 = (i == n_base - 1) ? (0.5 * w.th) : (u1 + dx1);
        double y_lo = u1;
        double y_hi = w.th - u1;
        if (y_hi <= y_lo + 1e-13) continue;
        int ny = std::max(10, int(n_base * (y_hi - y_lo) / (w.th - 2.0 * w.nu)) + 1);
        double dy = (y_hi - y_lo) / ny;
        for (int j = 0; j < ny; ++j) {
            double u2 = y_lo + j * dy;
            double v2 = (j == ny - 1) ? y_hi : (u2 + dy);
            i3b_eval_box(w, u1, v1, u2, v2, 0, max_d, thr, lb_out, ub_out);
        }
    }
}

template <int K>
struct BoxSolver {
    const WeightCfg& w;
    int max_d;
    double thr;
    bool need_lb;
    int half_masks[1 << (K - 1)];
    int n_masks;
    double lb_acc, ub_acc;
    uint64_t leaves;

    BoxSolver(const WeightCfg& w_, int md, double thr_, bool nlb)
        : w(w_), max_d(md), thr(thr_), need_lb(nlb), n_masks(0), lb_acc(0.0), ub_acc(0.0), leaves(0) {
        int full = (1 << K) - 1;
        for (int m = 1; m < full; m += 2) half_masks[n_masks++] = m;
    }

    void eval_box(const double lo_in[K - 1], const double hi_in[K - 1], int depth) {
        double a[K], b[K];
        for (int j = 0; j < K - 1; ++j) { a[j] = lo_in[j]; b[j] = hi_in[j]; }
        const double eps = 1e-12;
        for (int pass = 0; pass < 2; ++pass) {
            for (int j = 1; j < K - 1; ++j) if (a[j] < a[j - 1]) a[j] = a[j - 1];
            for (int j = K - 3; j >= 0; --j) if (b[j] > b[j + 1]) b[j] = b[j + 1];
            double s_lo = 0.0, s_hi = 0.0;
            for (int j = 0; j < K - 1; ++j) {
                if (a[j] > b[j] + 1e-15) return;
                s_lo += a[j]; s_hi += b[j];
            }
            double xk_lo = std::max(a[K - 2], 1.0 - s_hi);
            double xk_hi = 1.0 - s_lo;
            if (xk_lo > xk_hi + 1e-15) return;
            if (b[K - 2] > xk_hi) b[K - 2] = xk_hi;
            for (int j = 0; j < K - 1; ++j) {
                double o_lo = (s_lo - a[j]) + xk_lo;
                double o_hi = (s_hi - b[j]) + xk_hi;
                if (b[j] > 1.0 - o_lo) b[j] = 1.0 - o_lo;
                if (a[j] < 1.0 - o_hi) a[j] = 1.0 - o_hi;
            }
        }
        double s_lo = 0.0, s_hi = 0.0;
        for (int j = 0; j < K - 1; ++j) {
            if (a[j] > b[j] + 1e-15) return;
            s_lo += a[j]; s_hi += b[j];
        }
        a[K - 1] = std::max(a[K - 2], 1.0 - s_hi);
        b[K - 1] = 1.0 - s_lo;
        if (a[K - 1] > b[K - 1] + 1e-15) return;

        bool fin = need_lb;
        if (fin) {
            for (int j = 0; j < K - 2; ++j) {
                if (b[j] > a[j + 1] - eps) { fin = false; break; }
            }
            if (fin && s_hi + b[K - 2] > 1.0 - eps) fin = false;
        }

        for (int mi = 0; mi < n_masks; ++mi) {
            int mask = half_masks[mi];
            double ls = 0.0, us = 0.0;
            for (int j = 0; j < K; ++j) {
                if ((mask >> j) & 1) { ls += a[j]; us += b[j]; }
            }
            if (ls >= w.th + eps && us <= w.hi_t - eps) return;
            if (fin && !(us < w.th - eps || ls > w.hi_t + eps)) fin = false;
        }

        int m_max = 0, m_min = 0;
        for (int j = 0; j < K; ++j) {
            if (a[j] < w.th + eps) ++m_max;
            if (b[j] < w.th - eps) ++m_min;
        }
        double w_lo = 1.0 - m_max;
        double w_hi = need_lb ? (1.0 - m_min) : 0.0;
        int t_max = 0;
        for (int i = 0; i < K; ++i) {
            if (a[i] >= w.th + eps) continue;
            for (int j = i + 1; j < K; ++j) {
                if (a[j] >= w.th + eps) continue;
                double ls2 = a[i] + a[j], us2 = b[i] + b[j];
                if (ls2 < w.th + eps) {
                    double plo, phi;
                    p2_interval(w, a[i], b[i], a[j], b[j], plo, phi);
                    if (us2 < w.th - eps) {
                        w_lo += plo;
                        if (need_lb) w_hi += phi;
                    } else {
                        w_lo += std::min(0.0, plo);
                        if (need_lb) w_hi += std::max(0.0, phi);
                    }
                    for (int l = j + 1; l < K; ++l) {
                        if (a[l] >= w.th + eps) continue;
                        double ls3 = ls2 + a[l];
                        if (ls3 < w.th + eps) {
                            ++t_max;
                            double us3 = us2 + b[l];
                            if (w.p3_is_one) {
                                if (K != 6) w_lo -= 1.0;
                                if (need_lb && us3 < w.th - eps) w_hi -= 1.0;
                            } else {
                                double tlo = 1.0 - w.l3 * us3;
                                double thi = 1.0 - w.l3 * ls3;
                                w_lo -= std::max(0.0, thi);
                                if (need_lb) {
                                    if (us3 < w.th - eps) w_hi -= tlo;
                                    else w_hi -= std::min(0.0, tlo);
                                }
                            }
                            if (w.g4 > 0.0) {
                                for (int r = l + 1; r < K; ++r) {
                                    if (ls3 + a[r] < w.th + eps) {
                                        if (us3 + b[r] < w.th - eps) {
                                            w_lo += w.g4;
                                            if (need_lb) w_hi += w.g4;
                                        } else if (need_lb) {
                                            w_hi += w.g4;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if (K == 6 && w.p3_is_one) w_lo -= std::min(10, t_max);

        double w_neg_ub = (w.id == 0 && K == 5) ? (0.5 * t_max) : std::max(0.0, -w_lo);
        double w_neg_lb = (need_lb && fin) ? std::max(0.0, -w_hi) : 0.0;
        if (w_neg_ub > 0.0) w_neg_ub += 1e-12;
        if (w_neg_ub <= 0.0 && w_neg_lb <= 0.0) return;

        double vol = 1.0, den_lo = 1.0, den_hi = 1.0;
        for (int j = 0; j < K - 1; ++j) {
            vol *= std::max(0.0, b[j] - a[j]);
            den_lo *= std::max(w.nu, a[j]);
            if (need_lb) den_hi *= b[j];
        }
        den_lo *= std::max(w.nu, a[K - 1]);
        if (need_lb) den_hi *= b[K - 1];
        double ub = w_neg_ub * vol / den_lo;
        double lb = (need_lb && fin && den_hi > 0.0) ? (w_neg_lb * vol / den_hi) : 0.0;
        double gap = need_lb ? (ub - lb) : ub;
        if (depth < max_d && gap > thr) {
            int split_j = 0;
            double best_w = b[0] - a[0];
            for (int j = 1; j < K - 1; ++j) {
                double ww = b[j] - a[j];
                if (ww > best_w) { best_w = ww; split_j = j; }
            }
            double mid = 0.5 * (a[split_j] + b[split_j]);
            double b1[K - 1], a2[K - 1];
            for (int j = 0; j < K - 1; ++j) { b1[j] = b[j]; a2[j] = a[j]; }
            b1[split_j] = mid;
            a2[split_j] = mid;
            eval_box(a, b1, depth + 1);
            eval_box(a2, b, depth + 1);
            return;
        }
        ++leaves;
        lb_acc += lb;
        ub_acc += ub;
    }

    void rec(int idx, double prev_lo, double sum_lo, int n_base, double lo_acc[K - 1], double hi_acc[K - 1]) {
        int rem = K - idx;
        double max_v = (1.0 - sum_lo) / rem;
        if (max_v <= prev_lo + 1e-14) return;
        if (idx == K - 1) {
            eval_box(lo_acc, hi_acc, 0);
            return;
        }
        double step = (max_v - prev_lo) / n_base;
        for (int s = 0; s < n_base; ++s) {
            double aa = prev_lo + s * step;
            double bb = (s == n_base - 1) ? max_v : (aa + step);
            if (sum_lo + aa * rem > 1.0 + 1e-14) break;
            lo_acc[idx] = aa;
            hi_acc[idx] = bb;
            rec(idx + 1, aa, sum_lo + aa, n_base, lo_acc, hi_acc);
        }
    }
};

static double fact_d(int n) {
    double r = 1.0;
    for (int i = 2; i <= n; ++i) r *= i;
    return r;
}

static double analytic_ub_k(const WeightCfg& w, int k) {
    double rem = 1.0 - k * w.nu;
    if (rem <= 0.0) return 0.0;
    double vol = std::pow(rem, k - 1) / (fact_d(k) * fact_d(k - 1));
    double min_p = std::pow(w.nu, k - 1) * (1.0 - (k - 1) * w.nu);
    int np = k * (k - 1) / 2;
    int nt = k * (k - 1) * (k - 2) / 6;
    double p2_neg = std::max(0.0, -w.p2_glb);
    double wm = (w.id == 0 && k == 7) ? 6.5 : ((k - 1) + nt + np * p2_neg);
    return wm * vol / min_p;
}

int main() {
    std::string mode;
    int id;
    double th;
    int tight;
    std::cout << std::setprecision(12);
    std::cout << "[";
    bool first = true;
    while (std::cin >> mode >> id >> th >> tight) {
        WeightCfg w = make_cfg(id, th);
        if (!first) std::cout << ",";
        first = false;
        if (mode == "LB") {
            double i3al, i3au, i3bl, i3bu;
            i3a_bounds(th, 15000, i3al, i3au);
            i3b_bounds(w, tight ? 180 : 120, tight ? 10 : 7, tight ? 1e-8 : 2e-7, i3bl, i3bu);
            double u4, u5, u6, u7;
            {
                BoxSolver<4> s4(w, tight ? 18 : 13, tight ? 1e-8 : 1e-7, false);
                double lo[3], hi[3]; s4.rec(0, w.nu, 0.0, tight ? 32 : 20, lo, hi);
                u4 = s4.ub_acc;
            }
            {
                BoxSolver<5> s5(w, tight ? 15 : 10, tight ? 2e-8 : 2e-7, false);
                double lo[4], hi[4]; s5.rec(0, w.nu, 0.0, tight ? 12 : 8, lo, hi);
                u5 = s5.ub_acc;
            }
            {
                BoxSolver<6> s6(w, tight ? 13 : 9, tight ? 5e-8 : 5e-7, false);
                double lo[5], hi[5]; s6.rec(0, w.nu, 0.0, tight ? 6 : 4, lo, hi);
                u6 = s6.ub_acc;
            }
            double u7_an = analytic_ub_k(w, 7);
            if (w.id == 0 || u7_an <= 2e-4) {
                u7 = u7_an;
            } else {
                BoxSolver<7> s7(w, tight ? 12 : 8, tight ? 1e-7 : 1e-6, false);
                double lo[6], hi[6]; s7.rec(0, w.nu, 0.0, 3, lo, hi);
                u7 = std::min(s7.ub_acc, u7_an);
            }
            double u8 = (th > 4.0 / 9.0 + 1e-12) ? analytic_ub_k(w, 8) : 0.0;
            double u9 = (th > 4.0 / 9.0 + 1e-12) ? analytic_ub_k(w, 9) : 0.0;
            double clb = 1.0 - (i3au + i3bu + u4 + u5 + u6 + u7 + u8 + u9);
            std::cout << "{\"mode\":\"LB\",\"id\":" << id << ",\"th\":" << th
                      << ",\"I3a_ub\":" << i3au << ",\"I3b_ub\":" << i3bu
                      << ",\"I4_ub\":" << u4 << ",\"I5_ub\":" << u5
                      << ",\"I6_ub\":" << u6 << ",\"I7_ub\":" << u7
                      << ",\"I8_ub\":" << u8 << ",\"I9_ub\":" << u9
                      << ",\"C_det_lb\":" << clb << "}";
        } else {
            double i3al, i3au, i3bl, i3bu;
            i3a_bounds(th, 15000, i3al, i3au);
            i3b_bounds(w, 160, 9, 2e-8, i3bl, i3bu);
            BoxSolver<4> s4(w, 18, 1e-8, true);
            double lo[3], hi[3]; s4.rec(0, w.nu, 0.0, 32, lo, hi);
            double cub = 1.0 - (i3al + i3bl + s4.lb_acc);
            std::cout << "{\"mode\":\"UB\",\"id\":" << id << ",\"th\":" << th
                      << ",\"I3a_lb\":" << i3al << ",\"I3b_lb\":" << i3bl
                      << ",\"I4_lb\":" << s4.lb_acc
                      << ",\"C_det_ub\":" << cub << "}";
        }
    }
    std::cout << "]\n";
    return 0;
}
"""

WEIGHT_IDS = {
    "g32": 0,
    "two_slope_dom": 1,
    "shifted_lin": 2,
    "lin_M9": 3,
    "2step_lin": 4,
    "AB_0_7": 5,
    "AB_m05_75": 6,
    "AB_m05_75_g4": 7,
    "optimistic_step_04": 8,
}

SIGN_NONNEG_FN = {
    "g32": lambda th: True,
    "two_slope_dom": lambda th: True,
    "shifted_lin": lambda th: True,
    "lin_M9": lambda th: th <= 4.0 / 9.0 + 1e-12,
    "2step_lin": lambda th: True,
    "AB_0_7": lambda th: False,
    "AB_m05_75": lambda th: False,
    "AB_m05_75_g4": lambda th: False,
    "optimistic_step_04": lambda th: True,
}


def run_cpp_kernel(lb_jobs, ub_jobs):
    lines = []
    for wname, th, tight in lb_jobs:
        lines.append(f"LB {WEIGHT_IDS[wname]} {th:.17g} {1 if tight else 0}")
    for wname, th in ub_jobs:
        lines.append(f"UB {WEIGHT_IDS[wname]} {th:.17g} 1")
    payload = "\n".join(lines) + "\n"
    with tempfile.TemporaryDirectory() as td:
        src = Path(td) / "kernel.cpp"
        exe = Path(td) / "kernel"
        src.write_text(CPP_KERNEL_SRC, encoding="utf-8")
        subprocess.run(["g++", "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
        proc = subprocess.run([str(exe)], input=payload, text=True, capture_output=True, check=True)
    raw = json.loads(proc.stdout)
    cert_rows = []
    nogo_rows = []
    lb_idx = 0
    ub_idx = 0
    for rec in raw:
        if rec["mode"] == "LB":
            wname, th, _ = lb_jobs[lb_idx]
            lb_idx += 1
            nu = 1.0 - 2.0 * th
            cert_rows.append(
                {
                    "weight": wname,
                    "theta": round(th, 8),
                    "theta_label": "4/9" if abs(th - 4.0 / 9.0) < 1e-12 else f"{th:.4f}",
                    "nu": round(nu, 8),
                    "half_width": round(0.5 - th, 8),
                    "alternating_sign_nonneg": SIGN_NONNEG_FN[wname](th),
                    "I3a_ub": round(rec["I3a_ub"], 7),
                    "I3b_ub": round(rec["I3b_ub"], 7),
                    "I4_ub": round(rec["I4_ub"], 7),
                    "I5_ub": round(rec["I5_ub"], 7),
                    "I6_ub": round(rec["I6_ub"], 7),
                    "I7_ub": round(rec["I7_ub"], 7),
                    "I8_ub": round(rec["I8_ub"], 9),
                    "I9_ub": round(rec["I9_ub"], 12),
                    "C_minus_det_lb": round(rec["C_det_lb"], 7),
                }
            )
        else:
            wname, th = ub_jobs[ub_idx]
            ub_idx += 1
            lbl = "4/9" if abs(th - 4.0 / 9.0) < 1e-12 else ("5/11" if abs(th - 5.0 / 11.0) < 1e-12 else f"{th:.4f}")
            nogo_rows.append(
                {
                    "weight": wname,
                    "theta": round(th, 8),
                    "theta_label": lbl,
                    "I3a_lb": round(rec["I3a_lb"], 7),
                    "I3b_lb": round(rec["I3b_lb"], 7),
                    "I4_lb": round(rec["I4_lb"], 7),
                    "C_minus_det_ub": round(rec["C_det_ub"], 7),
                    "strictly_negative_proved": rec["C_det_ub"] < 0.0,
                }
            )
    return cert_rows, nogo_rows


def main():
    t0 = time.time()
    TABLES.mkdir(parents=True, exist_ok=True)

    print("[1/4] Exact rational structure of H_sup(theta) cap R^k (k >= 8)...")
    p1 = part1_polytope_structure()
    print(
        f"      72/72 k=8 ideals solved in exact Fraction with dual verification; "
        f"unique ideal on (4/9, 5/11) is max={p1['k8_unique_feasible_ideal_on_4_9_to_5_11']['max_low_0indexed']}, "
        f"2nd threshold = {p1['k8_second_smallest_ideal_threshold']} (> 5/11)."
    )

    print("[2/4] Exact rational admissibility checks & diagnostic spot-checks...")
    p2 = part2_algebraic_admissibility()
    print(
        f"      AB(0,7) & AB(-1/2,15/2) exact CS certificates verified on (2/5, 9/20]; "
        f"quad k=6 counterexample = {p2['single_param_quadratic_k6_counterexample']['exact_1_star_g_float']:+.5f}."
    )

    print("[3/4] Compiling & running g++ -O3 deterministic outer-interval kernel (ZERO Monte Carlo)...")
    lb_jobs = [
        ("g32", 0.4400, False),
        ("g32", 0.4435, True),
        ("shifted_lin", 4.0 / 9.0, False),
        ("shifted_lin", 0.4450, True),
        ("lin_M9", 0.4435, False),
        ("lin_M9", 4.0 / 9.0, False),
        ("lin_M9", 0.4460, False),
        ("lin_M9", 0.4475, True),
        ("2step_lin", 0.4435, False),
        ("2step_lin", 4.0 / 9.0, False),
        ("2step_lin", 0.4460, False),
        ("2step_lin", 0.4480, False),
        ("2step_lin", 0.4490, True),
        ("AB_0_7", 4.0 / 9.0, False),
        ("AB_0_7", 0.4480, False),
        ("AB_0_7", 0.4490, False),
        ("AB_0_7", 0.4500, True),
        ("AB_m05_75", 0.4435, False),
        ("AB_m05_75", 4.0 / 9.0, False),
        ("AB_m05_75", 0.4460, False),
        ("AB_m05_75", 0.4480, False),
        ("AB_m05_75", 0.4490, False),
        ("AB_m05_75", 0.4500, True),
        ("AB_m05_75_g4", 0.4500, True),
    ]
    ub_jobs = [
        ("g32", 4.0 / 9.0),
        ("two_slope_dom", 4.0 / 9.0),
        ("shifted_lin", 0.4460),
        ("lin_M9", 0.4490),
        ("2step_lin", 0.4500),
        ("optimistic_step_04", 0.4500),
        ("optimistic_step_04", 0.4510),
        ("optimistic_step_04", 0.4520),
        ("optimistic_step_04", 5.0 / 11.0),
    ]
    cert_rows, nogo_rows = run_cpp_kernel(lb_jobs, ub_jobs)

    for r in cert_rows:
        print(
            f"      [{r['weight']:12s}] th={r['theta_label']:6s}: C^-_det >= {r['C_minus_det_lb']:+.6f} "
            f"(I3a={r['I3a_ub']:.5f}, I3b={r['I3b_ub']:.5f}, I4={r['I4_ub']:.5f}, "
            f"I5={r['I5_ub']:.5f}, I6={r['I6_ub']:.5f}, I7={r['I7_ub']:.5f}, "
            f"I8={r['I8_ub']:.2e}, I9={r['I9_ub']:.2e})"
        )

    print("[4/4] Deterministic upper-bound No-Go / barrier certifications:")
    for r in nogo_rows:
        print(
            f"      [UB {r['weight']:18s}] th={r['theta_label']:6s}: C^- <= {r['C_minus_det_ub']:+.6f} "
            f"(I3a_lb={r['I3a_lb']:.5f}, I3b_lb={r['I3b_lb']:.5f}, I4_lb={r['I4_lb']:.5f}) "
            f"neg={r['strictly_negative_proved']}"
        )

    def find_lb(wn, lbl):
        return [r for r in cert_rows if r["weight"] == wn and r["theta_label"] == lbl][0]["C_minus_det_lb"]

    def find_ub(wn, lbl):
        return [r for r in nogo_rows if r["weight"] == wn and r["theta_label"] == lbl][0]["C_minus_det_ub"]

    assert find_lb("g32", "0.4435") > 0.0
    assert find_lb("shifted_lin", "4/9") > 0.0
    assert find_lb("shifted_lin", "0.4450") > 0.0
    assert find_lb("lin_M9", "4/9") > 0.0
    assert find_lb("lin_M9", "0.4475") > 0.0
    assert find_lb("2step_lin", "0.4490") > 0.0
    assert find_lb("AB_m05_75", "0.4500") > 0.0
    assert find_lb("AB_m05_75_g4", "0.4500") > 0.0
    assert find_ub("g32", "4/9") < 0.0
    assert find_ub("two_slope_dom", "4/9") < 0.0
    assert find_ub("shifted_lin", "0.4460") < 0.0
    assert find_ub("lin_M9", "0.4490") < 0.0
    assert find_ub("2step_lin", "0.4500") < 0.0
    assert find_ub("optimistic_step_04", "0.4510") < 0.0
    assert find_ub("optimistic_step_04", "5/11") < 0.0

    elapsed = round(time.time() - t0, 2)
    out = {
        "author": "Amir Hossein Vahedi",
        "affiliation": "Independent Researcher",
        "orcid": "0009-0006-4036-7052",
        "frontier": "frontier5_fm_beyond_4_9",
        "elapsed_seconds": elapsed,
        "method": "Exact Fraction simplex/duals + self-compiling g++ -O3 -std=c++17 deterministic outer-interval 3D/4D/5D/6D box enclosures (ZERO Monte Carlo in certified bounds)",
        "part1_polytope_structure": p1,
        "part2_algebraic_admissibility": p2,
        "part3_deterministic_lower_bounds": cert_rows,
        "part4_deterministic_nogo_upper_bounds": nogo_rows,
    }
    out_path = TABLES / "frontier5_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"[PASS] Frontier 5 complete in {elapsed}s -> {out_path}")


if __name__ == "__main__":
    main()

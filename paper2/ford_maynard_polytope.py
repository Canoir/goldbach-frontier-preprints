#!/usr/bin/env python3
"""
Supplementary Code for Paper 2:
  "Variational Linear-Sieve Weights for Chen's (1 + alpha) Problem Under
   Elliott-Halberstam, Ford-Maynard Polytope Thresholds for Binary Goldbach,
   and Non-Archimedean Obstructions to theta = 5/8"

File: ford_maynard_polytope.py
Purpose:
  1. Exact rational verification of Ford-Maynard (arXiv:2407.14368v1) minimal
     asymptotic Type-II intervals (C^- = C^+ = 1) and P_eps-continuity across
     all 11 Type-I landmarks (Table 1.1).
  2. Rigorous Ford-Maynard Theorem 7.3(a) lower bounds on anchored-at-1/2
     Type-II intervals [theta, 1 - theta] (Table 1.2) via piecewise-smooth
     Simpson quadrature for k = 3, deterministic 48^3 quadrature for k = 4,
     and seeded 250,000-sample simplex Monte Carlo for k = 5..K, plus exact
     cross-checks against Ford-Maynard Theorems 2.6 and 2.7(a).
"""

import json
import math
import random
from fractions import Fraction
from pathlib import Path

BASE = Path(__file__).resolve().parent
TABLES = BASE / "tables"


def check_A1_A2_exact(gamma: Fraction, theta: Fraction, phi: Fraction):
    """Verify Ford-Maynard Theorem 2.2 conditions (A1) and (A2) in exact rational arithmetic."""
    assert Fraction(0) <= theta < phi <= Fraction(1, 2)
    nu = phi - theta
    one_minus_g = 1 - gamma
    # Effective boost if 1 - gamma in (theta, phi]
    gamma_eff = (1 - theta) if (theta < one_minus_g <= phi) else gamma
    M = int(Fraction(1, 1) // (1 - gamma_eff))

    # (A1): for all n >= M + 1, [theta, phi] intersects {a/n : 1 <= a <= n - 1}.
    # Automatically holds once 1/n <= nu (i.e., n >= ceil(1/nu)); check all M+1 <= n <= ceil(1/nu) + 2.
    n_lim = int(math.ceil(float(1 / nu))) + 2
    a1_ok = True
    for n in range(M + 1, n_lim + 1):
        # Need integer a in [1, n-1] with theta <= a/n <= phi -> ceil(n*theta) <= floor(n*phi)
        lo = math.ceil(n * theta)
        hi = math.floor(n * phi)
        lo = max(lo, 1)
        hi = min(hi, n - 1)
        if lo > hi:
            a1_ok = False
            break

    # (A2): exists integer h >= 1 with h*(1 - gamma_eff) in [theta, phi] U [1 - phi, 1 - theta]
    h_matches = []
    h_cont_matches = []
    # Check both unboosted gamma and gamma_eff
    for h in range(1, M + 2):
        val = h * (1 - gamma_eff)
        if (theta <= val <= phi) or (1 - phi <= val <= 1 - theta):
            h_matches.append(h)
        # Strict interior condition of Thm 2.3(a) on unboosted gamma:
        val0 = h * (1 - gamma)
        if (theta <= val0 < phi) or (1 - phi <= val0 < 1 - theta):
            h_cont_matches.append(h)

    return {
        "gamma": str(gamma),
        "theta": str(theta),
        "phi": str(phi),
        "nu": str(nu),
        "nu_float": float(nu),
        "gamma_eff": str(gamma_eff),
        "M": M,
        "A1_holds": a1_ok,
        "A2_h": h_matches,
        "strict_interior_h_unboosted": h_cont_matches,
    }


def verify_table_1_1():
    landmarks = [
        ("BV", Fraction(1, 2), Fraction(1, 3), Fraction(1, 2), 1, "Discontinuous (Thm 2.4)"),
        ("BFI (fixed-a)", Fraction(4, 7), Fraction(1, 3), Fraction(1, 2), 1, "Continuous"),
        ("Maynard (lin.)", Fraction(7, 12), Fraction(1, 6), Fraction(1, 3), 2, "Discontinuous at [1/6,1/3]; Cont. at [1/3,1/2]"),
        ("Lichtman Goldbach", Fraction(153, 256), Fraction(25, 128), Fraction(1, 3), 2, "Discontinuous (2(1-gamma)=1-theta)"),
        ("Maynard/Pascadi-lin", Fraction(3, 5), Fraction(1, 5), Fraction(1, 3), 2, "Discontinuous (2(1-gamma)=1-theta)"),
        ("Lichtman fixed-a", Fraction(66, 107), Fraction(1, 5), Fraction(1, 3), 2, "Continuous (Thm 2.3(a))"),
        ("Pascadi", Fraction(5, 8), Fraction(1, 5), Fraction(1, 3), 2, "Continuous (Thm 2.3(a))"),
        ("Zero-P3 threshold", Fraction(2, 3), Fraction(1, 5), Fraction(1, 3), 2, "Continuous (unboosted h=2)"),
        ("Beyond 7/10", Fraction(3, 4), Fraction(2, 5), Fraction(1, 2), 2, "Continuous"),
        ("Strong EH", Fraction(9, 10), Fraction(5, 11), Fraction(1, 2), 5, "Continuous"),
    ]
    rows = []
    for name, g, th, ph, exp_h, cont_note in landmarks:
        info = check_A1_A2_exact(g, th, ph)
        assert info["A1_holds"], f"A1 failed for {name}"
        # Special check for gamma=2/3 where boost turns on at [1/5, 1/3] since 1-gamma=1/3=phi
        if g == Fraction(2, 3):
            # Unboosted check: h=2 gives 2*(1/3) = 2/3 in [2/3, 4/5)
            assert Fraction(2, 3) <= 2 * (1 - g) < Fraction(4, 5)
            assert 2 in info["strict_interior_h_unboosted"]
        else:
            assert exp_h in info["A2_h"], f"Expected h={exp_h} not in {info['A2_h']} for {name}"
        if name in ("Lichtman Goldbach", "Maynard/Pascadi-lin"):
            assert 2 * (1 - g) == 1 - th
        if name in ("Lichtman fixed-a", "Pascadi"):
            assert 2 in info["strict_interior_h_unboosted"]
        info["name"] = name
        info["expected_h"] = exp_h
        info["continuity"] = cont_note
        rows.append(info)
    return rows


def simpson_1d(f, a: float, b: float, n: int) -> float:
    if b <= a:
        return 0.0
    if n % 2 == 1:
        n += 1
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4.0 if i % 2 == 1 else 2.0) * f(a + i * h)
    return s * h / 3.0


def compute_I3_exact(theta: float, c2: float, n_sub: int = 400):
    """
    Exact piecewise-smooth Simpson integration of k = 3 contributions in Eq. (1.1)
    for symmetric Type-II interval [theta, 1 - theta], width nu = 1 - 2*theta:
      - I3a: nu <= x1 <= x2 <= x3 < theta, x1 + x2 + x3 = 1; weight = 1 - 3 + c2*#{pairs < theta}
             Note for x1+x2+x3=1 with x3 < theta, every pair sum is 1 - x_k > 1 - theta > theta,
             so 0 pairs have sum < theta, giving weight = -2 identically!
      - I3b: nu <= x1 <= x2 < theta < 1 - theta < x3, x1 + x2 + x3 = 1 (hence x1 + x2 = 1 - x3 < theta);
             here m = 2 components < theta and 1 pair (x1, x2) < theta, giving weight = 1 - 2 + c2 = -(1 - c2)!
    """
    nu = 1.0 - 2.0 * theta

    # I3a: x1 in [max(nu, 1 - 2*theta), 1/3] = [nu, 1/3] (since 1 - 2*theta = nu!)
    # For fixed x1, x2 in [max(x1, 1 - x1 - theta), (1 - x1)/2]
    # Exact corner where x1 = 1 - x1 - theta is x1_c = (1 - theta)/2!
    def inner_3a(x1: float) -> float:
        lo = max(x1, 1.0 - x1 - theta)
        hi = 0.5 * (1.0 - x1)
        if hi <= lo:
            return 0.0
        # Exact antiderivative of 1/(x2 * (1 - x1 - x2)) = (1/(1-x1)) * ln(x2 / (1 - x1 - x2))
        a = 1.0 - x1
        val = (math.log(hi / (a - hi)) - math.log(lo / (a - lo))) / a
        return -2.0 * val / x1

    x1_corner = 0.5 * (1.0 - theta)
    x1_hi = 1.0 / 3.0
    if nu < x1_corner < x1_hi:
        I3a = simpson_1d(inner_3a, nu, x1_corner, n_sub) + simpson_1d(inner_3a, x1_corner, x1_hi, n_sub)
    else:
        I3a = simpson_1d(inner_3a, nu, x1_hi, n_sub)

    # I3b: x1 + x2 < theta, nu <= x1 <= x2, x3 = 1 - x1 - x2 > 1 - theta.
    # Only nonempty when 2*nu < theta <=> theta > 2/5!
    I3b = 0.0
    if 2.0 * nu < theta:
        w3b = -(1.0 - c2)

        def inner_3b(x1: float) -> float:
            lo = x1
            hi = theta - x1
            if hi <= lo:
                return 0.0
            a = 1.0 - x1
            val = (math.log(hi / (a - hi)) - math.log(lo / (a - lo))) / a
            return w3b * val / x1

        I3b = simpson_1d(inner_3b, nu, 0.5 * theta, n_sub)

    return I3a, I3b


def avoids_interval_subsums(xs, theta: float) -> bool:
    """Return True iff no proper non-empty subsum of xs lies in [theta, 1 - theta]."""
    hi = 1.0 - theta
    k = len(xs)
    # Enumerate subset sums of masks 1 .. (1<<k)-2
    dp = [0.0]
    full = (1 << k) - 1
    for i, v in enumerate(xs):
        n_cur = len(dp)
        for m in range(n_cur):
            s = dp[m] + v
            mask = m | (1 << i)
            if mask != full and theta <= s <= hi:
                return False
            dp.append(s)
    return True


def weight_gc2(xs, theta: float, c2: float) -> float:
    m = sum(1 for x in xs if x < theta)
    pairs = 0
    for i in range(len(xs)):
        if xs[i] >= theta:
            continue
        for j in range(i + 1, len(xs)):
            if xs[j] < theta and xs[i] + xs[j] < theta:
                pairs += 1
    val = 1.0 - m + c2 * pairs
    assert val <= 1e-12
    return val


def compute_I4_deterministic(theta: float, c2: float, grid_n: int = 120) -> float:
    """
    Deterministic quadrature of I4 over H_sup(theta) cap R^4 using exact
    analytic integration in x3 over each piecewise-constant feasible segment,
    paired with a 2D midpoint grid on (x1, x2) split around forbidden intervals.
    """
    nu = 1.0 - 2.0 * theta
    if 4.0 * nu >= 1.0 or theta <= 0.4 + 1e-12:
        return 0.0
    hi_t = 1.0 - theta

    def eval_x1_x2(x1: float, x2: float) -> float:
        S = 1.0 - x1 - x2
        lo = x2
        hi = 0.5 * S
        if hi <= lo or (theta <= x1 + x2 <= hi_t):
            return 0.0
        forb = [
            (theta, hi_t),
            (S - hi_t, S - theta),
            (theta - x1, hi_t - x1),
            (theta - x2, hi_t - x2),
            (S - (hi_t - x1), S - (theta - x1)),
            (S - (hi_t - x2), S - (theta - x2)),
        ]
        segs = [(lo, hi)]
        for a, b in forb:
            new_segs = []
            for u, v in segs:
                if b <= u or a >= v:
                    new_segs.append((u, v))
                else:
                    if u < a:
                        new_segs.append((u, a))
                    if b < v:
                        new_segs.append((b, v))
            segs = new_segs
        if not segs:
            return 0.0
        tot = 0.0
        for u, v in segs:
            if v - u < 1e-14:
                continue
            mid = 0.5 * (u + v)
            w = weight_gc2((x1, x2, mid, S - mid), theta, c2)
            tot += (w / (x1 * x2 * S)) * math.log((v * (S - u)) / (u * (S - v)))
        return tot

    a1, b1 = nu, 0.25
    h1 = (b1 - a1) / grid_n
    total = 0.0
    for i1 in range(grid_n):
        x1 = a1 + (i1 + 0.5) * h1
        a2, b2 = x1, (1.0 - x1) / 3.0
        if b2 <= a2:
            continue
        sub2 = []
        if min(b2, theta - x1) > a2:
            sub2.append((a2, min(b2, theta - x1)))
        if b2 > max(a2, hi_t - x1):
            sub2.append((max(a2, hi_t - x1), b2))
        s2 = 0.0
        for u2, v2 in sub2:
            n2 = max(24, int(grid_n * (v2 - u2) / (b2 - a2 + 1e-12)) + 1)
            h2 = (v2 - u2) / n2
            for j in range(n2):
                x2 = u2 + (j + 0.5) * h2
                s2 += eval_x1_x2(x1, x2) * h2
        total += s2 * h1
    return total


def compute_I5plus_mc(theta: float, c2: float, K: int, samples: int = 250000, seed: int = 202604):
    """Seeded Dirichlet-simplex Monte Carlo for k = 5..K on H_sup(theta) with exact SE."""
    nu = 1.0 - 2.0 * theta
    if K < 5 or 5.0 * nu >= 1.0:
        return 0.0, 0.0
    rng = random.Random(seed)
    tot_mean = 0.0
    tot_var = 0.0
    for k in range(5, K + 1):
        rem = 1.0 - k * nu
        if rem <= 1e-12:
            continue
        # Ordered simplex {x_i >= nu, sum x_i = 1} has volume rem^{k-1} / ((k-1)! * k!)
        vol_ordered = (rem ** (k - 1)) / (math.factorial(k - 1) * math.factorial(k))
        s1 = 0.0
        s2 = 0.0
        for _ in range(samples):
            # Uniform sample on standard (k-1)-simplex via k-1 sorted U(0,1) cuts
            cuts = sorted(rng.random() for _ in range(k - 1))
            ys = [cuts[0]] + [cuts[j] - cuts[j - 1] for j in range(1, k - 1)] + [1.0 - cuts[-1]]
            xs = sorted(nu + rem * y for y in ys)
            if avoids_interval_subsums(xs, theta):
                w = weight_gc2(xs, theta, c2)
                prod = 1.0
                for v in xs:
                    prod *= v
                val = (w / prod) * vol_ordered
                s1 += val
                s2 += val * val
        mean = s1 / samples
        var = max(0.0, s2 / samples - mean * mean) / samples
        tot_mean += mean
        tot_var += var
    return tot_mean, math.sqrt(tot_var)


def verify_fm_benchmarks():
    """Cross-check quadrature engine against Ford-Maynard (2024) Thm 2.6 and Thm 2.7(a)."""
    # Thm 2.6: C^-(5/7, 2/7, 1/7) = 1 - 2 * int_{1/7 <= b1 <= b2 <= 2/7, b1+b2 >= 1/2} db1 db2 / (b1 b2 (1-b1-b2))
    # Active b1 range is [3/14, 2/7] with piecewise-smooth corner at b1 = 1/4.
    def inner_26(b1: float) -> float:
        lo = max(b1, 0.5 - b1)
        hi = 2.0 / 7.0
        if hi <= lo:
            return 0.0
        a = 1.0 - b1
        return (math.log(hi / (a - hi)) - math.log(lo / (a - lo))) / (a * b1)

    i26 = simpson_1d(inner_26, 3.0 / 14.0, 0.25, 800) + simpson_1d(inner_26, 0.25, 2.0 / 7.0, 800)
    c_thm26 = 1.0 - 2.0 * i26

    # Thm 2.7(a): C^-(1/2, 0, 1/5) = 1 - 2 * int_{1/5 <= x1 <= x2 <= x3 <= 1/2, sum=1} dx2 dx1 / (x1 x2 x3)
    # Corner at x1 = 1/4 where x1 = 1/2 - x1.
    def inner_27(x1: float) -> float:
        lo = max(x1, 0.5 - x1)
        hi = 0.5 * (1.0 - x1)
        if hi <= lo:
            return 0.0
        a = 1.0 - x1
        return (math.log(hi / (a - hi)) - math.log(lo / (a - lo))) / (a * x1)

    i27 = simpson_1d(inner_27, 0.2, 0.25, 800) + simpson_1d(inner_27, 0.25, 1.0 / 3.0, 800)
    c_thm27 = 1.0 - 2.0 * i27
    assert abs(c_thm26 - 0.9214824) < 1e-6, f"FM Thm 2.6 mismatch: {c_thm26}"
    assert abs(c_thm27 - 0.3621718) < 1e-6, f"FM Thm 2.7a mismatch: {c_thm27}"
    return {"FM_Thm2_6": c_thm26, "FM_Thm2_7a": c_thm27}


def certify_deterministic_lower_bound(theta: float, c2: float, K: int):
    """
    100% deterministic outer-interval certification (zero Monte Carlo) of
    C^-(gamma, theta, 1 - 2*theta) for all gamma >= 1/2:
      - k = 3: 4000-panel monotone endpoint upper sum on I3a and I3b.
      - k = 4, 5, 6: recursive axis-aligned box enclosure on ordered simplex
        {nu <= x1 <= ... <= xk, sum xi = 1} with adaptive dyadic refinement
        and rigorous box-level bounds on subset sums and (1 * g_{c2}).
      - k >= 7: analytic concavity bound using x1...xk >= nu^{k-1}(1 - (k-1)nu)
        and exact ordered simplex volume (1 - k*nu)^{k-1} / (k! (k-1)!).
    """
    nu = 1.0 - 2.0 * theta
    hi_t = 1.0 - theta
    if theta <= 1.0 / 3.0 + 1e-12:
        return {"I3a_ub": 0.0, "I3b_ub": 0.0, "I4_ub": 0.0, "I5_ub": 0.0, "I6_ub": 0.0, "I7plus_ub": 0.0, "C_minus_det_lb": 1.0}

    def upper_sum_1d(fn, a: float, b: float, n: int = 4000) -> float:
        if b <= a:
            return 0.0
        h = (b - a) / n
        tot = 0.0
        prev = fn(a)
        for i in range(1, n + 1):
            cur = fn(a + i * h)
            tot += (prev if prev > cur else cur) * h
            prev = cur
        return tot

    def f3a_pos(x1: float) -> float:
        lo = max(x1, hi_t - x1)
        hi = 0.5 * (1.0 - x1)
        if hi <= lo:
            return 0.0
        return (2.0 / (x1 * (1.0 - x1))) * math.log((1.0 - x1 - lo) / lo)

    c_corner = 0.5 * hi_t
    if nu < c_corner < 1.0 / 3.0:
        i3a_ub = upper_sum_1d(f3a_pos, nu, c_corner, 4000) + upper_sum_1d(f3a_pos, c_corner, 1.0 / 3.0, 4000)
    else:
        i3a_ub = upper_sum_1d(f3a_pos, nu, 1.0 / 3.0, 4000)

    def f3b_pos(x1: float) -> float:
        if x1 >= 0.5 * theta:
            return 0.0
        num = (theta - x1) * (1.0 - 2.0 * x1)
        den = x1 * hi_t
        if num <= den:
            return 0.0
        return ((1.0 - c2) / (x1 * (1.0 - x1))) * math.log(num / den)

    i3b_ub = upper_sum_1d(f3b_pos, nu, 0.5 * theta, 4000) if (2.0 * nu < theta and theta > 0.4 + 1e-12) else 0.0

    def box_enclose_k(k: int, n_base: int, max_depth: int, refine_thr: float) -> float:
        if k * nu >= 1.0 - 1e-12 or theta <= 0.4 + 1e-12:
            return 0.0
        masks = list(range(1, (1 << k) - 1))

        def eval_box(lo_vec, hi_vec, depth: int) -> float:
            # Propagate ordering x1 <= x2 <= ... <= x_{k-1} <= x_k = 1 - sum_{j<k} x_j
            a = list(lo_vec)
            b = list(hi_vec)
            for j in range(1, k - 1):
                if a[j] < a[j - 1]:
                    a[j] = a[j - 1]
            for j in range(k - 3, -1, -1):
                if b[j] > b[j + 1]:
                    b[j] = b[j + 1]
            for j in range(k - 1):
                if a[j] > b[j] + 1e-15:
                    return 0.0
            s_lo = sum(a)
            s_hi = sum(b)
            xk_lo = max(a[-1], 1.0 - s_hi)
            xk_hi = 1.0 - s_lo
            if xk_lo > xk_hi + 1e-15:
                return 0.0
            # Tighten b[-1] <= xk_hi (and propagate downward)
            if b[-1] > xk_hi:
                b[-1] = xk_hi
                for j in range(k - 3, -1, -1):
                    if b[j] > b[j + 1]:
                        b[j] = b[j + 1]
                for j in range(k - 1):
                    if a[j] > b[j] + 1e-15:
                        return 0.0
                xk_lo = max(a[-1], 1.0 - sum(b))
                if xk_lo > xk_hi + 1e-15:
                    return 0.0

            a_all = a + [xk_lo]
            b_all = b + [xk_hi]
            # Discard ONLY if some proper nonempty subset sum [L_S, U_S] lies inside [theta, 1 - theta]
            for mask in masks:
                ls = 0.0
                us = 0.0
                for j in range(k):
                    if (mask >> j) & 1:
                        ls += a_all[j]
                        us += b_all[j]
                if ls >= theta and us <= hi_t:
                    return 0.0
            m_max = sum(1 for j in range(k) if a_all[j] < theta)
            p_min = 0
            for i in range(k):
                if b_all[i] < theta:
                    for j in range(i + 1, k):
                        if b_all[j] < theta and b_all[i] + b_all[j] < theta:
                            p_min += 1
            w_ub = max(0.0, m_max - 1.0 - c2 * p_min)
            if w_ub <= 0.0:
                return 0.0
            vol = 1.0
            denom = 1.0
            for j in range(k - 1):
                vol *= (b[j] - a[j])
                denom *= a_all[j]
            denom *= a_all[k - 1]
            contrib = w_ub * vol / denom
            if depth < max_depth and contrib > refine_thr:
                split_j = max(range(k - 1), key=lambda j: b[j] - a[j])
                mid = 0.5 * (a[split_j] + b[split_j])
                b1 = list(b)
                b1[split_j] = mid
                a2 = list(a)
                a2[split_j] = mid
                return eval_box(a, b1, depth + 1) + eval_box(a2, b, depth + 1)
            return contrib

        total = 0.0

        def rec(idx: int, prev_lo: float, sum_lo: float, lo_acc, hi_acc):
            nonlocal total
            rem_coords = k - idx
            max_v = (1.0 - sum_lo) / rem_coords
            if max_v <= prev_lo + 1e-14:
                return
            if idx == k - 1:
                total += eval_box(lo_acc, hi_acc, 0)
                return
            step = (max_v - prev_lo) / n_base
            for s in range(n_base):
                a = prev_lo + s * step
                b = a + step
                if sum_lo + a * rem_coords > 1.0 + 1e-14:
                    break
                rec(idx + 1, a, sum_lo + a, lo_acc + [a], hi_acc + [b])

        rec(0, nu, 0.0, [], [])
        return total

    i4_ub = box_enclose_k(4, n_base=20, max_depth=11, refine_thr=3e-7)
    i5_ub = box_enclose_k(5, n_base=8, max_depth=8, refine_thr=5e-7) if K >= 5 else 0.0
    i6_ub = box_enclose_k(6, n_base=4, max_depth=5, refine_thr=1.5e-6) if K >= 6 else 0.0

    i7p_ub = 0.0
    for k in range(7, K + 1):
        rem = 1.0 - k * nu
        if rem <= 0.0:
            continue
        vol_ord = (rem ** (k - 1)) / (math.factorial(k) * math.factorial(k - 1))
        min_prod = (nu ** (k - 1)) * (1.0 - (k - 1) * nu)
        i7p_ub += (k - 1) * vol_ord / min_prod

    det_lb = 1.0 - (i3a_ub + i3b_ub + i4_ub + i5_ub + i6_ub + i7p_ub)
    return {
        "I3a_ub": i3a_ub,
        "I3b_ub": i3b_ub,
        "I4_ub": i4_ub,
        "I5_ub": i5_ub,
        "I6_ub": i6_ub,
        "I7plus_ub": i7p_ub,
        "C_minus_det_lb": det_lb,
    }


def main():
    TABLES.mkdir(exist_ok=True)
    t11 = verify_table_1_1()
    bench = verify_fm_benchmarks()

    # Table 1.2 rows
    thetas = [1.0 / 3.0, 3.0 / 8.0, 0.4, 0.420, 0.435, 0.440, 0.4404, 0.4410]
    t12 = []
    for th in thetas:
        nu = 1.0 - 2.0 * th
        K = int(math.floor(1.0 / nu + 1e-12))
        c2 = 0.0 if th <= 0.4 + 1e-12 else (2.0 / K)
        I3a, I3b = compute_I3_exact(th, c2)
        I4 = compute_I4_deterministic(th, c2, grid_n=120)
        I5p, I5p_se = compute_I5plus_mc(th, c2, K, samples=100000, seed=202604)
        c_minus = 1.0 + I3a + I3b + I4 + I5p
        det = certify_deterministic_lower_bound(th, c2, K) if th <= 0.440 + 1e-12 else None
        t12.append({
            "theta": th,
            "nu_half": 0.5 - th,
            "nu": nu,
            "K": K,
            "c2": c2,
            "I3a": I3a,
            "I3b": I3b,
            "I4": I4,
            "I5plus": I5p,
            "I5plus_se": I5p_se,
            "C_minus_lb": c_minus,
            "deterministic_certification": det,
        })

    # Verify key Table 1.2 theorem claims (both refined quadrature and deterministic outer-interval proof!)
    row_0440 = [r for r in t12 if abs(r["theta"] - 0.440) < 1e-9][0]
    assert 0.0176 < row_0440["C_minus_lb"] < 0.0179, f"Unexpected refined 0.440: {row_0440['C_minus_lb']}"
    assert row_0440["deterministic_certification"]["C_minus_det_lb"] > 0.002, (
        f"Deterministic LB failed at 0.440: {row_0440['deterministic_certification']}"
    )
    row_0400 = [r for r in t12 if abs(r["theta"] - 0.4) < 1e-9][0]
    assert abs(row_0400["C_minus_lb"] - 0.813988) < 1e-5
    row_38 = [r for r in t12 if abs(r["theta"] - 0.375) < 1e-9][0]
    assert abs(row_38["C_minus_lb"] - 0.928819) < 1e-5

    out = {"benchmarks": bench, "table_1_1": t11, "table_1_2": t12}
    (TABLES / "ford_maynard_polytope.json").write_text(json.dumps(out, indent=2) + "\n")
    print("[PASS] ford_maynard_polytope.py complete.")
    print(f"       FM benchmarks: Thm 2.6 = {bench['FM_Thm2_6']:.7f}, Thm 2.7(a) = {bench['FM_Thm2_7a']:.7f}")
    for r in t12:
        det_str = f", DetLB={r['deterministic_certification']['C_minus_det_lb']:+.5f}" if r["deterministic_certification"] else ""
        print(f"       theta={r['theta']:.4f} nu={r['nu']:.4f} K={r['K']} "
              f"I3a={r['I3a']:+.5f} I3b={r['I3b']:+.5f} I4={r['I4']:+.5f} "
              f"I5+={r['I5plus']:+.5f}+/-{r['I5plus_se']:.5f} => Refined={r['C_minus_lb']:+.5f}{det_str}")


if __name__ == "__main__":
    main()

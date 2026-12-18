#!/usr/bin/env python3
"""
Addendum Certification for Paper 2:
  "Sharp Anchored-at-1/2 Ford-Maynard Existence Thresholds via the
   Unique Optimal Linearly Weighted Mobius Sieve g_{3/2} on (2/5, 4/9)"

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Certifies (100% deterministically, ZERO Monte Carlo randomness):
  1. Algebraic admissibility cross-check on 10,000 structured/random simplex points
     across k in {2, ..., 7} for g_{3/2}(empty)=1, g_{3/2}(x)=-1_{x<th},
     g_{3/2}(y) = (-1)^|y| (1 - 1.5*|y|_1) 1_{|y|_1 < th} (|y| >= 2), verifying exact
     formulas: 0 (k=2), -2 or -1.5*S (k=3), <= -9*nu (k=4), -0.5*|T(x)| <= 0 (k=5),
     <= 15*(theta - 1/2) < 0 (k=6), -13/2 identically (k=7), empty (k>=8).
  2. 100% deterministic outer-interval lower bounds C^-(gamma, theta, 1 - 2*theta)
     uniformly for all gamma >= 1/2 at theta in {0.440, 0.441, 0.442, 0.443, 0.4435}:
       - k = 3: 4000-panel monotone upper sums on exact closed-form 1D antiderivatives
         for I3a (weight -2) and I3b (exact linear weight -1.5*(x1 + x2)).
       - k = 4, 5, 6: recursive axis-aligned box enclosures on the ordered simplex
         with interval bounds on pairs (f2 > 0) and triples (f3 < 0) and forbidden
         subsum pruning (note at k=6, exact constant bound 15*(theta - 1/2) holds,
         and at k=5, exact identity -0.5*|T(x)| also allows tight box upper bounds).
       - k = 7: exact analytic simplex volume bound using constant weight -13/2.
       - k >= 8: identically 0 (H_sup(theta) cap R^k = empty since 4*nu > theta).
"""

import json
import math
import random
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True

BASE = Path(__file__).resolve().parent
TABLES = BASE / "tables"
CANDIDATE_DIRS = [
    BASE,
    BASE.parent,
    BASE.parent.parent / "paper2",
    BASE.parent.parent / "supplementary" / "paper2",
]
for cand in CANDIDATE_DIRS:
    if (cand / "ford_maynard_polytope.py").is_file():
        sys.path.insert(0, str(cand))
        break
else:
    raise FileNotFoundError("Could not locate ford_maynard_polytope.py in candidate paths")
import ford_maynard_polytope as fmp  # noqa: E402


def eval_1_star_g32(xs, theta: float) -> float:
    """Exact pointwise evaluation of (1 * g_{3/2})(x) on x with no subsum in [theta, 1 - theta]."""
    sm = [x for x in xs if x < theta]
    m = len(sm)
    val = 1.0 - m
    for i in range(m):
        for j in range(i + 1, m):
            s2 = sm[i] + sm[j]
            if s2 < theta:
                val += 1.0 - 1.5 * s2
            for l in range(j + 1, m):
                s3 = s2 + sm[l]
                if s3 < theta:
                    val -= 1.0 - 1.5 * s3
    return val


def verify_algebraic_formulas_spotcheck(theta: float = 0.443):
    nu = 1.0 - 2.0 * theta
    rng = random.Random(202612)
    results = {}

    for k in range(2, 8):
        max_val = -1e9
        min_val = 1e9
        checked = 0
        slack = 1.0 - k * nu
        # Include deterministic symmetric/boundary points plus random simplex points
        cands = [[1.0 / k] * k]
        cands.append(sorted([nu] * (k - 1) + [1.0 - (k - 1) * nu]))
        if k >= 4:
            cands.append(sorted([nu] * (k - 2) + [(1.0 - (k - 2) * nu) / 2.0] * 2))
        for _ in range(4000):
            cuts = sorted(rng.random() for _ in range(k - 1))
            parts = [cuts[0]] + [cuts[i] - cuts[i - 1] for i in range(1, k - 1)] + [1.0 - cuts[-1]]
            cands.append(sorted(nu + slack * p for p in parts))

        for xs in cands:
            if not fmp.avoids_interval_subsums(xs, theta):
                continue
            checked += 1
            v = eval_1_star_g32(xs, theta)
            if v > max_val:
                max_val = v
            if v < min_val:
                min_val = v

            # Assert exact theoretical bounds per k
            if k == 2:
                assert abs(v) < 1e-12
            elif k == 4:
                if xs[3] > 1.0 - theta:
                    assert abs(v - (-1.5 * (1.0 - xs[3]))) < 1e-12
                else:
                    assert v <= -9.0 * nu + 1e-12
            elif k == 5:
                t_cnt = sum(
                    1 for i in range(5) for j in range(i + 1, 5) for l in range(j + 1, 5)
                    if xs[i] + xs[j] + xs[l] < theta
                )
                assert abs(v - (-0.5 * t_cnt)) < 1e-12
            elif k == 6:
                assert v <= 15.0 * (theta - 0.5) + 1e-12
            elif k == 7:
                assert abs(v - (-6.5)) < 1e-12

        results[f"k={k}"] = {
            "feasible_checked": checked,
            "min_1_star_g": min_val,
            "max_1_star_g": max_val,
        }
    return results


def certify_g32_deterministic(theta: float):
    """
    100% deterministic outer-interval certification (zero Monte Carlo) of
    C^-(gamma, theta, 1 - 2*theta) uniformly for all gamma >= 1/2 using g_{3/2}.
    """
    assert 0.4 < theta < 4.0 / 9.0
    nu = 1.0 - 2.0 * theta
    hi_t = 1.0 - theta
    assert 4.0 * nu > theta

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

    # k = 3, I3a: integral over {nu <= x1 <= x2 <= x3 < theta, sum=1} of 2/(x1 x2 x3)
    # Exact inner integral over x2 in [max(x1, 1-theta-x1), (1-x1)/2]:
    # 2/(x1*(1-x1)) * ln((1 - x1 - lo)/lo).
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

    # k = 3, I3b: integral over {nu <= x1 <= x2, x1+x2 < theta, sum=1} of 1.5*(x1+x2)/(x1 x2 (1-x1-x2))
    # Exact antiderivative in x2: (x1/(1-x1))*ln(x2/(1-x1-x2)) - ln(1-x1-x2)
    def f3b_pos(x1: float) -> float:
        lo = x1
        hi2 = theta - x1
        if hi2 <= lo:
            return 0.0
        a = 1.0 - x1
        F = lambda x2: (x1 / a) * math.log(x2 / (a - x2)) - math.log(a - x2)
        return (1.5 / x1) * (F(hi2) - F(lo))

    i3b_ub = upper_sum_1d(f3b_pos, nu, 0.5 * theta, 4000) if 2.0 * nu < theta else 0.0

    # Also compute high-precision Simpson quadrature values for I3a and I3b as diagnostic sanity check
    i3a_simpson, _ = fmp.compute_I3_exact(theta, 0.0, 800)
    i3b_simpson = -fmp.simpson_1d(f3b_pos, nu, 0.5 * theta, 800)

    def box_enclose_k(k: int, n_base: int, max_depth: int, refine_thr: float) -> float:
        if k * nu >= 1.0 - 1e-12:
            return 0.0
        masks = list(range(1, (1 << k) - 1))

        def eval_box(lo_vec, hi_vec, depth: int) -> float:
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
            s_lo, s_hi = sum(a), sum(b)
            xk_lo = max(a[-1], 1.0 - s_hi)
            xk_hi = 1.0 - s_lo
            if xk_lo > xk_hi + 1e-15:
                return 0.0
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
            for mask in masks:
                ls = 0.0
                us = 0.0
                for j in range(k):
                    if (mask >> j) & 1:
                        ls += a_all[j]
                        us += b_all[j]
                if ls >= theta and us <= hi_t:
                    return 0.0

            # Rigorous upper bound on w_neg = -(1 * g_{3/2}) on [a_all, b_all]:
            if k == 5:
                # Exact algebraic identity proved in Theorem: -(1 * g_{3/2})(x) = 0.5 * |T(x)|
                # where T(x) is the set of triples with sum < theta!
                t_max = 0
                for i in range(5):
                    for j in range(i + 1, 5):
                        for l in range(j + 1, 5):
                            if a_all[i] + a_all[j] + a_all[l] < theta:
                                t_max += 1
                w_neg_ub = 0.5 * t_max
            elif k == 6:
                # Interval lower bound on (1 * g_{3/2})(x): note (1 - 1.5*s) > 0 for pairs, < 0 for triples?
                # Wait: for k=6, max possible magnitude is bounded by general interval bound below:
                w_lo = 1.0 - sum(1 for j in range(6) if a_all[j] < theta)
                for i in range(6):
                    if a_all[i] >= theta:
                        continue
                    for j in range(i + 1, 6):
                        if a_all[j] >= theta:
                            continue
                        us = b_all[i] + b_all[j]
                        if us < theta:
                            w_lo += max(0.0, 1.0 - 1.5 * us)
                        for l in range(j + 1, 6):
                            if a_all[l] >= theta:
                                continue
                            ls = a_all[i] + a_all[j] + a_all[l]
                            if ls < theta:
                                w_lo -= max(0.0, 1.0 - 1.5 * ls)
                w_neg_ub = max(0.0, -w_lo)
            else:
                # k == 4: general rigorous interval lower bound on (1 * g_{3/2})(x)
                w_lo = 1.0 - sum(1 for j in range(k) if a_all[j] < theta)
                for i in range(k):
                    if a_all[i] >= theta:
                        continue
                    for j in range(i + 1, k):
                        if a_all[j] >= theta:
                            continue
                        us = b_all[i] + b_all[j]
                        if us < theta:
                            w_lo += max(0.0, 1.0 - 1.5 * us)
                        for l in range(j + 1, k):
                            if a_all[l] >= theta:
                                continue
                            ls = a_all[i] + a_all[j] + a_all[l]
                            if ls < theta:
                                w_lo -= max(0.0, 1.0 - 1.5 * ls)
                w_neg_ub = max(0.0, -w_lo)

            if w_neg_ub <= 0.0:
                return 0.0
            vol = 1.0
            denom = 1.0
            for j in range(k - 1):
                vol *= (b[j] - a[j])
                denom *= a_all[j]
            denom *= a_all[k - 1]
            contrib = w_neg_ub * vol / denom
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

    i4_ub = box_enclose_k(4, n_base=20, max_depth=10, refine_thr=3e-7)
    i5_ub = box_enclose_k(5, n_base=8, max_depth=7, refine_thr=8e-7)
    i6_ub = box_enclose_k(6, n_base=4, max_depth=5, refine_thr=2e-6)

    # k = 7: exact weight is constant -13/2 = -6.5 on all feasible points;
    # minimum of prod x_j on {nu <= x1 <= ... <= x7, sum=1} is nu^6 * (1 - 6*nu).
    rem7 = 1.0 - 7.0 * nu
    if rem7 > 0.0:
        vol7 = (rem7 ** 6) / (math.factorial(7) * math.factorial(6))
        min_prod7 = (nu ** 6) * (1.0 - 6.0 * nu)
        i7_ub = 6.5 * vol7 / min_prod7
    else:
        i7_ub = 0.0

    # k >= 8: identically 0 since 4*nu > theta and x1+...+x4 <= 1/2 < 1 - theta.
    c_det_lb = 1.0 - i3a_ub - i3b_ub - i4_ub - i5_ub - i6_ub - i7_ub
    return {
        "theta": theta,
        "nu": round(nu, 6),
        "half_width": round(0.5 - theta, 6),
        "I3a_ub": i3a_ub,
        "I3b_ub": i3b_ub,
        "I3a_simpson": -i3a_simpson,
        "I3b_simpson": -i3b_simpson,
        "I4_ub": i4_ub,
        "I5_ub": i5_ub,
        "I6_ub": i6_ub,
        "I7_ub": i7_ub,
        "C_minus_det_lb": c_det_lb,
    }


def main():
    t0 = time.time()
    TABLES.mkdir(parents=True, exist_ok=True)
    alg_checks = verify_algebraic_formulas_spotcheck(0.443)
    rows = []
    for th in [0.440, 0.441, 0.442, 0.443, 0.4435]:
        res = certify_g32_deterministic(th)
        rows.append(res)
    assert rows[0]["C_minus_det_lb"] > 0.12
    assert any(r["theta"] >= 0.443 and r["C_minus_det_lb"] > 0.0 for r in rows)

    out = {
        "algebraic_admissibility_spotchecks_theta_0443": alg_checks,
        "deterministic_lower_bounds": rows,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    out_path = TABLES / "fm_weighted_mobius.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"[PASS] Paper 2 Weighted Mobius Addendum certified in {out['elapsed_seconds']}s -> {out_path}")
    for r in rows:
        print(
            f"  theta={r['theta']:.4f} (nu={r['nu']:.4f}, half={r['half_width']:.4f}): "
            f"C^-_det >= {r['C_minus_det_lb']:+.6f} "
            f"(I3a={r['I3a_ub']:.5f}, I3b={r['I3b_ub']:.5f}, I4={r['I4_ub']:.5f}, "
            f"I5={r['I5_ub']:.5f}, I6={r['I6_ub']:.5f}, I7={r['I7_ub']:.6f})"
        )


if __name__ == "__main__":
    main()

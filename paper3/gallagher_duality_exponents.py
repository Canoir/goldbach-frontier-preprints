#!/usr/bin/env python3
"""
Supplementary Code for Paper 3:
  "Fixed-Modulus Gallagher Duality for Short-Interval Goldbach Representations
   and Bilinear Type-II Limits of Guth-Maynard Large-Value Estimates"

File: gallagher_duality_exponents.py
Purpose:
  Exact rational (fractions.Fraction) certification of:
    1. Theorem 1.1 & Corollary 1.2 (Table 1): Perelli-Pintz (A = 12/5),
       Tier 1 (A = 7/3), and Tier 2 (A = 30/13) exponents beta_0, gamma_0,
       beta_0 * gamma_0, and kappa_0 = (A_max - 2) / (4 - A_max).
    2. Theorem 1.3 (Table 2): Piecewise-optimal Quasi-GRH(Theta) phase diagram
       combining Montgomery's unconditional density exponent 3/(2 - Theta) with
       Huxley, Tier 1 (7/3), and Tier 2 (30/13), including exact crossover
       points Theta = 3/4, 5/7, 7/10, 4/5 and all 7 landmark rows in Table 2.
    3. Theorem 1.5 & Corollary 1.6 (Table 1): Polylogarithmic-q transfer into
       Grimmelt's framework (theta = theta_1 / 9: 21/40 -> 7/120, 13/25 -> 13/225).
"""

import json
from fractions import Fraction
from pathlib import Path

BASE = Path(__file__).resolve().parent
TABLES = BASE / "tables"


def exponents_from_A(A_max: Fraction):
    beta0 = Fraction(1, 1) - Fraction(1, 1) / A_max
    gamma0 = Fraction(2, 1) * (Fraction(1, 1) - Fraction(2, 1) / A_max)
    loc0 = beta0 * gamma0
    kappa0 = gamma0 / (Fraction(2, 1) - Fraction(2, 1) * gamma0)
    kappa0_alt = (A_max - 2) / (4 - A_max)
    assert kappa0 == kappa0_alt
    return {
        "A_max": str(A_max),
        "A_max_float": float(A_max),
        "beta_0": str(beta0),
        "beta_0_float": float(beta0),
        "gamma_0": str(gamma0),
        "gamma_0_float": float(gamma0),
        "localized_theta": str(loc0),
        "localized_theta_float": float(loc0),
        "kappa_0": str(kappa0),
        "kappa_0_float": float(kappa0),
    }


def verify_tier_records():
    pp = exponents_from_A(Fraction(12, 5))
    t1 = exponents_from_A(Fraction(7, 3))
    t2 = exponents_from_A(Fraction(30, 13))

    assert pp["beta_0"] == "7/12" and pp["gamma_0"] == "1/3" and pp["localized_theta"] == "7/36" and pp["kappa_0"] == "1/4"
    assert t1["beta_0"] == "4/7" and t1["gamma_0"] == "2/7" and t1["localized_theta"] == "8/49" and t1["kappa_0"] == "1/5"
    assert t2["beta_0"] == "17/30" and t2["gamma_0"] == "4/15" and t2["localized_theta"] == "34/225" and t2["kappa_0"] == "2/11"

    # Two-factor sieve-existence benchmarks in Table 1
    sieve_records = [
        ("Mikawa (1992)", Fraction(7, 12), Fraction(1, 4), Fraction(7, 48)),
        ("Jia (1996)", Fraction(7, 12), Fraction(1, 9), Fraction(7, 108)),
        ("Harman (2007)", Fraction(11, 20), Fraction(1, 9), Fraction(11, 180)),
        ("Grimmelt (2022)", Fraction(21, 40), Fraction(1, 9), Fraction(7, 120)),
        ("Corollary 1.6 (conditional on theta_1 = 13/25)", Fraction(13, 25), Fraction(1, 9), Fraction(13, 225)),
    ]
    sieve_out = []
    for name, th1, gam, expected in sieve_records:
        prod = th1 * gam
        assert prod == expected
        sieve_out.append({
            "result": name,
            "theta_1": str(th1),
            "gamma": str(gam),
            "phi_aa": str(gam / 2),
            "theta": str(prod),
            "theta_float": float(prod),
        })

    assert Fraction(13, 225) < Fraction(7, 120)
    return {"asymptotic_tiers": {"Perelli_Pintz": pp, "Tier_1": t1, "Tier_2": t2}, "sieve_records": sieve_out}


def verify_qgrh_phase_diagram():
    # Exact crossover points:
    # 1. Montgomery 3/(2 - sigma) == Huxley 3/(3*sigma - 1) <=> 2 - sigma = 3*sigma - 1 <=> sigma = 3/4 (A = 12/5)
    assert Fraction(3, 1) / (2 - Fraction(3, 4)) == Fraction(12, 5)
    assert Fraction(3, 1) / (3 * Fraction(3, 4) - 1) == Fraction(12, 5)
    # 2. Montgomery 3/(2 - Theta) == Tier 1 (7/3) <=> 2 - Theta = 9/7 <=> Theta = 5/7
    assert Fraction(3, 1) / (2 - Fraction(5, 7)) == Fraction(7, 3)
    # 3. Montgomery 3/(2 - sigma) == Tier 2 GM 15/(3 + 5*sigma) <=> 3 + 5*sigma = 5*(2 - sigma) <=> 10*sigma = 7 <=> sigma = 7/10 (A = 30/13)
    assert Fraction(3, 1) / (2 - Fraction(7, 10)) == Fraction(30, 13)
    assert Fraction(15, 1) / (3 + 5 * Fraction(7, 10)) == Fraction(30, 13)
    # 4. Tier 2 GM 15/(3 + 5*sigma) == Huxley 3/(3*sigma - 1) <=> 5*(3*sigma - 1) = 3 + 5*sigma <=> 10*sigma = 8 <=> sigma = 4/5 (A = 15/7)
    assert Fraction(15, 1) / (3 + 5 * Fraction(4, 5)) == Fraction(15, 7)
    assert Fraction(3, 1) / (3 * Fraction(4, 5) - 1) == Fraction(15, 7)

    # Check closed-form Montgomery formulas on (1/2, 3/4]:
    # A(Theta) = 3/(2 - Theta) => beta_0 = (1+Theta)/3, gamma_0 = (4*Theta - 2)/3, loc = (1+Theta)(4*Theta - 2)/9
    def qgrh_A(Theta: Fraction, tier: str) -> Fraction:
        A_mont = Fraction(3, 1) / (2 - Theta)
        if tier == "uncond":
            return A_mont if Theta <= Fraction(3, 4) else Fraction(12, 5)
        elif tier == "tier1":
            return min(A_mont, Fraction(7, 3)) if Theta <= Fraction(3, 4) else Fraction(7, 3)
        elif tier == "tier2":
            return min(A_mont, Fraction(30, 13)) if Theta <= Fraction(3, 4) else Fraction(30, 13)
        raise ValueError(tier)

    # Landmark rows of Table 2
    landmarks = [
        ("1/2", Fraction(1, 2)),
        ("3/5", Fraction(3, 5)),
        ("2/3", Fraction(2, 3)),
        ("7/10", Fraction(7, 10)),
        ("5/7", Fraction(5, 7)),
        ("3/4", Fraction(3, 4)),
        ("4/5", Fraction(4, 5)),
    ]
    rows = []
    for label, Th in landmarks:
        row = {"Theta": label, "Theta_float": float(Th)}
        for tier in ("uncond", "tier1", "tier2"):
            A = qgrh_A(Th, tier)
            ex = exponents_from_A(A)
            if tier == "uncond" and Th <= Fraction(3, 4):
                assert Fraction(ex["beta_0"]) == (1 + Th) / 3
                assert Fraction(ex["gamma_0"]) == (4 * Th - 2) / 3
                assert Fraction(ex["localized_theta"]) == (1 + Th) * (4 * Th - 2) / 9
            row[tier] = {"A_max": ex["A_max"], "beta_0": ex["beta_0"], "gamma_0": ex["gamma_0"], "localized": ex["localized_theta"]}
        rows.append(row)

    # Assert exact Table 2 values
    by_th = {r["Theta"]: r for r in rows}
    assert by_th["1/2"]["uncond"]["gamma_0"] == "0" and by_th["1/2"]["uncond"]["localized"] == "0"
    assert by_th["3/5"]["uncond"]["gamma_0"] == "2/15" and by_th["3/5"]["uncond"]["localized"] == "16/225"
    assert by_th["2/3"]["uncond"]["gamma_0"] == "2/9" and by_th["2/3"]["uncond"]["localized"] == "10/81"
    assert by_th["7/10"]["uncond"]["gamma_0"] == "4/15" and by_th["7/10"]["uncond"]["localized"] == "34/225"
    assert by_th["5/7"]["uncond"]["gamma_0"] == "2/7" and by_th["5/7"]["tier2"]["gamma_0"] == "4/15"
    assert by_th["5/7"]["tier1"]["localized"] == "8/49" and by_th["5/7"]["tier2"]["localized"] == "34/225"
    assert by_th["3/4"]["uncond"]["gamma_0"] == "1/3" and by_th["3/4"]["uncond"]["localized"] == "7/36"
    assert by_th["4/5"]["uncond"]["gamma_0"] == "1/3" and by_th["4/5"]["tier1"]["gamma_0"] == "2/7" and by_th["4/5"]["tier2"]["gamma_0"] == "4/15"

    return {
        "crossovers": {
            "Montgomery_Huxley": {"sigma": "3/4", "A": "12/5"},
            "Montgomery_Tier1": {"Theta": "5/7", "A": "7/3"},
            "Montgomery_Tier2": {"sigma": "7/10", "A": "30/13"},
            "Tier2_Huxley": {"sigma": "4/5", "A": "15/7"},
        },
        "table_2_qgrh": rows,
    }


def main():
    TABLES.mkdir(exist_ok=True)
    tiers = verify_tier_records()
    qgrh = verify_qgrh_phase_diagram()
    out = {**tiers, "qgrh_phase_diagram": qgrh}
    (TABLES / "gallagher_duality_exponents.json").write_text(json.dumps(out, indent=2) + "\n")
    print("[PASS] gallagher_duality_exponents.py complete.")
    print("       Table 1 tiers: PP=(7/12, 1/3, 7/36), Tier1=(4/7, 2/7, 8/49), Tier2=(17/30, 4/15, 34/225)")
    print("       Polylog-q transfer: 21/40 -> 7/120 (0.058333), 13/25 -> 13/225 (0.057778)")
    print("       Table 2 Quasi-GRH(Theta) crossovers & all 7 landmark rows verified exact.")


if __name__ == "__main__":
    main()

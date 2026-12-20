# Lean 4 Formalization — Paper 8 (`GoldbachShortIntervals`)

Standalone `Init`-only Lean 4 (`v4.37.1`) formalization of the exact algebraic and rational theorems in Paper 8:

> **Breaking Grimmelt's $7/120$ Short-Interval Binary Goldbach Threshold via Fixed-Modulus Harman–Watt–Wong Type-$\mathrm{I}_2$, Zero-$q$-Loss Chen–Gupta–Li Collapse, and Multilinear Buchstab Sieving**
> Amir Hossein Vahedi (`ORCID: 0009-0006-4036-7052`)

## Scope

Zero external dependencies (no Mathlib), zero `sorry`, zero `admit`, zero custom axioms:
1. **Zero-$q$-Loss Collapse of Chen–Gupta–Li Theorem 1.1 (`cgl_term3_le_term4_iff`, `cgl_eq_gm_p3_on_two_thirds_five_sixths`, `cgl_strict_win_14_15_3_4`):** Exact cross-multiplied proof that Term 3 $\le$ Term 4 uniformly for $\phi \le 4/9$ and $\nu \ge 2/3$; exact equivalence with $L_{\mathrm{GM,p3}}$ on $\nu \in [2/3, 5/6]$; strict win $1/2 < 14/25$ at $(\nu, \sigma) = (14/15, 3/4)$.
2. **Near-$\phi$ Unconditional HLS Collar Lemma (`hls_collar_negative_slope`, `hls_collar_excess_bound`):** For all rational $\phi \in (0, 1/10]$ and $\alpha \in (\phi, 5\phi/4]$, $k \ge 7$ implies $2\alpha - \frac{3}{2}k\alpha < 0$ and the HM-$L^4$ excess satisfies $f_{\mathrm{HM},1}(\sigma_{1,0}) \le \frac{\phi-1}{4} + \frac{3}{20}(1 + \frac{\phi}{4}) < -\frac{1}{20} < 0$.
3. **Exact `B-CGL(1/18)` Endpoint $31/252$ & Pinch Drop $-17/1080$ (`bcgl_endpoint_collision`, `bcgl_pinch_16_135`):** Exact collision verification at $k_1 = 8, k_2 = 1, \sigma_{1,0} = 45/62, \sigma_2^* = 19/26, r = 34/63, \nu_2 = 13/14$, and exact pinch drop from $0$ to $-17/1080$ at $\alpha = 16/135$.
4. **Fixed-$q$ Harman–Watt–Wong (2004) Theorem 1 Exponent Algebra & Global $U$-Monotonicity (`hww_exponent_identities`, `hww_validity_cap_5_13`, `hww_split1_split2_peaks`, `hww_perron_tail_negative`, `hww_three_regime_eq_lt_half`):** Exact identities $\frac{1}{2} - \frac{25}{64} = \frac{7}{64}$, $T_q \ge q^{3/5} \iff \phi \le 5/13$, Split 1 (`89/128`, `25/32`) and Split 2 (`89/256`, `25/64`) exact peak values, strict negativity of all four Perron–Plancherel tail exponents ($-1, -5/4, -3/2, -7/4 < 0$), and 3-regime $E_q$ exponent $\frac{2}{6(1-\phi/6)} < \frac{1}{2}$ for all $\phi \le 1/10$.
5. **Egyptian-Fraction $m$-Linear HLS Criterion (`egyptian_hls_margin_positive`)** and **Exact Two-Factor Binary Goldbach Exponent Identities (`goldbach_two_factor_exponents`)** certifying exact rational products $\theta = 2\theta_1 \phi < 7/120$ for all headline unconditional and conditional thresholds.
6. **Frontier 9 & v2 Certified Addendum (`hww4_m1_exclusion_sufficient`, `hww5_m1_exclusion_sufficient`, `frontier9_two_factor_exponents`, `frontier9_hww_split1_peaks`, 21 theorems total):** Exact $m=1$ exclusion guards for Depth-5 `HWW-4` and Depth-6 partial `HWW-5` Buchstab transfers, exact Split 1 peak values and $E_q < 1/2$ at $\phi \in \{5/97, 3/58, 3/64, 2/43\}$, and exact rational inequalities certifying $21/388 < 63/1160 < 3/55 < 7/128 < 21/380$ (Track 1 unconditional) and $21/430 < 63/1280 < 1/20 < 63/1240$ (Track 3 conditional).

*(Note: Full Buchstab quadrature and outward-safe deterministic box sweeps remain certified in `verify_paper8.py` with independent exact Python `fractions.Fraction` boundary-box re-audits.)*

## Verify

```bash
lake build
lake env lean VerifyAxioms.lean
```

# Lean 4 Formalization — Paper 6 (`HigherFrobeniusSlopes`)

Standalone `Init`-only Lean 4 (`v4.37.1`) formalization of the core algebraic theorems of:

> **Higher $p$-adic Frobenius Slopes, the Half-Slope Theorem, and Sharp Unit-Root Thresholds for Higher Teichmüller Twists on $\mathbb{F}_{p^r}[T^p]$-Cosets**
> Amir Hossein Vahedi (`ORCID: 0009-0006-4036-7052`, Zenodo DOI: `10.5281/zenodo.25407368`)

## Scope

Zero external dependencies (no Mathlib), zero `sorry`, zero `admit`, zero custom axioms:
- **Theorem 1.1 (`theorem_1_1_logderiv_valuation_floor`, `theorem_1_1_term_valuation`, `p3_corollaries_S3_S9`):** Proves $t - v_p(t) \ge 1$ (and $\ge 2$ for $t \ge 2$) via $3^a \ge a + 2$ ($a \ge 1$), yielding the universal valuation floor $1 + v_p(m)$ ($9 \mid S_3$, $27 \mid S_9$ at $p = 3$).
- **Theorem 1.2 (`theorem_1_2_single_shift`, `theorem_1_2_stickelberger_ax_katz_bound`, `theorem_1_2_lt_threshold_ge_r`):** Exact Stickelberger–Ax–Katz inequality for all $p \ge 3, r \ge 1, d \ge 1, M \ge 1, 1 \le j \le p - 2$, plus the threshold corollary $jM < (p-1)d \implies v_\mathfrak{p} \ge r$.
- **Theorem 1.3 & Corollary 1.4 (`theorem_1_3_half_slope_cyclic_pigeonhole`, `theorem_1_3_digit_shift_forces_s_eq_1`, `theorem_1_3_half_slope_contradiction`, `cor_1_4_girard_waring_valuation`):** Cyclic pigeonhole on $\mathbb{Z}/r\mathbb{Z}$, exact cyclic digit-shift telescoping $s_{u^*} = 1$, degree saturation $|e^*| = (p-1)d$, and Girard–Waring partition valuation floor $\ge \lceil p/2 \rceil + 1$.
- **Theorem 1.6 (`theorem_1_6_higher_layer_drops`, `theorem_1_6_equivariant_projector`):** Strict downward $z$-degree shift for all $m \ge 1$ and exact uniqueness $t = j$ (fixed point $b = p - 2 - j$) on $m = 0$.
- **Theorem 1.7 (`theorem_1_7_degree_vanishing_nilpotency`, `theorem_1_7_deriv_image_equiv`, `theorem_1_7_n_min_bounds`, `first_unit_root_triples`):** Strict upper-triangularity/nilpotency when $jM < (p-1)d$, coefficient-level derivative-image equivalence $Q^j \in \operatorname{im}(d/dY) \iff (f_0')^j \in \operatorname{im}(d/dT)$, and exact $d=1$ minimal degree $n_{\min}(p,j) = 1 + \lceil (p-1)/j \rceil \in [3, (p+1)/2]$.

*(Note: Exhaustive finite-field coset sweeps and Stickelberger–Cartier enumeration for $p = 3, r = 3, d \le 5$ remain verified in `verify_paper6.py`.)*

## Verify

```bash
lake build
lake env lean VerifyAxioms.lean
```

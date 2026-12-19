# Lean 4 Formalization — Paper 5 (`FordMaynardPolytopes`)

Standalone `Init`-only Lean 4 (`v4.37.1`) formalization of the core algebraic theorems of:

> **Exact Higher-Dimensional Polytopes and Breaking $\theta = 4/9$ to $\theta = 9/20$ in the Anchored Ford–Maynard Prime-Producing Sieve**
> Amir Hossein Vahedi (`ORCID: 0009-0006-4036-7052`, Zenodo DOI: `10.5281/zenodo.25407145`)

## Scope

Zero external dependencies (no Mathlib), zero `sorry`, zero `admit`, zero custom axioms:
- **Theorem 1.1 (`theorem_1_1_emptiness`, `theorem_1_1_witness`):** Exact emptiness threshold $\theta_k = \lfloor k/2 \rfloor / (2\lfloor k/2 \rfloor + 1)$ for all $k \ge 2$, explicit witness $\mathbf{w}_k$ for $\theta \in (\theta_k, 1/2)$, and exact values $\theta_8 = \theta_9 = 4/9$, $\theta_{10} = \theta_{11} = 5/11$.
- **Theorem 1.2 (`five_nu_gt_theta`, `size_ge_5_above_one_minus_theta`, `complement_size_le_km5_below_theta`):** Subset-size collapse on $(4/9, 5/11)$.
- **Theorem 1.3(1) (`xStar_avoids_4_9`, `xStar_triple_sum_2169_500`, `theorem_1_3_two_slope_necessity`):** Two-slope linear necessity inequalities and exhaustive subset-avoidance check over all $62$ proper nonempty subsets of $\mathbf{x}^* \in H_{\mathrm{sup}}(4/9) \cap \mathbb{R}^6$.
- **Theorem 1.4 (`theorem_1_4_*`):** Algebraic admissibility of clipped-linear weights $g_M$ ($M \ge 11/4$) across $k \ge 2$ on $(2/5, 5/11)$.
- **Theorem 1.7 & Lemma 1.8 (`theorem_1_7_*`, `lemma_1_8_r4_augmentation`):** Exact $\Delta_5$ linear/quadratic constant-sum invariants, Cauchy–Schwarz bound, continuous quadratic convexity proof across all rational $S \in [3/10, 9/20]$ for $\mathrm{AB}(0, 7)$ and $\mathrm{AB}(-1/2, 15/2)$, exact $t = 2$ factorization on $[1/10, 1/9]$, and $r = 4$ augmentation ($g_4 = 1/3$).

*(Note: Numerical outer-interval quadrature bounds $I_k^{\mathrm{ub}}$ and the $72$-ideal rational simplex sweep remain verified in `verify_paper5.py`.)*

## Verify

```bash
lake build
lake env lean VerifyAxioms.lean
```

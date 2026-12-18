# Lean 4 Machine-Verified Formalization — Paper 4 Core Theorems

**Paper:** *Rectangular Exterior-Power Cartier Rank Collapse, Universal Nilpotency, and Global Zero Unit-Root Slopes for $\mathbb{F}_{p^r}[T^p]$-Cosets* ([DOI: 10.5281/zenodo.25397950](https://doi.org/10.5281/zenodo.25397950))  
**Author:** Amir Hossein Vahedi (`Independent Researcher`, ORCID: `0009-0006-4036-7052`)

Pure Lean 4 (`Init`-only, zero Mathlib dependency, zero `sorry`, zero custom axioms).

## Verified Theorems (`CartierCollapse.lean`)

1. `im_deriv_iff_cartier_zero` & `cartier_shift_pow` (**Lemma 2.1 & Shift Equivariance**): Characterizes $Q \in \operatorname{im}(d/dY)$ and proves $\Lambda_p(Y^{pa} Q) = Y^a \Lambda_p(Q)$.
2. `cartierMat_eq_cartier_polyMul`: Identifies the rectangular Cartier matrix $C_{d+k_1, d+k_2}^{(p)}(Q_S)$ entry-for-entry with $\Lambda_p \circ M_{Q_S}$.
3. `rect_kernel_deg_le`, `rect_kernel_mem`, & `strict_deg_lin_indep` (**Theorem 1.1(2) Kernel & Linear Independence**): Exact degree cancellation $\deg(Y^{pa} R_S) \le d - 2 + k_2$, kernel containment, and linear independence of $\{Y^{pa} R_S : 0 \le a \le k_1\}$ over any commutative field $K$.
4. `pigeonhole_lin_dep`, `rank_collapse_image_dep`, & `theorem_1_1_rank_collapse` (**Theorem 1.1(2) Rank Collapse**): Proves over any field $K$ that $\operatorname{rank}(C_{d+k_1, d+k_2}^{(p)}(Q_S)) \le d - 2 - (k_1 - k_2) \le d - 2 < d - 1$ (every $(d-1)$-tuple in the image is linearly dependent, annihilating $\bigwedge^{d-1} C_{d+k_1, d+k_2}^{(p)}(Q_S)$).
5. `theorem_1_5_boundary_rank_collapse` (**Theorem 1.5(1)**): Proves the $M = pd$ sharp boundary rank collapse $\le d - 1 - (k_1 - k_2) \le d - 2$ for every strictly sub-diagonal block $k_1 > k_2$.
6. `theorem_1_2_nilpotency` & `theorem_1_2_semilinear_vanishing` (**Theorem 1.2**): Proves global nilpotency $\Psi^{L+1} = 0$ and semilinear vanishing $\Psi^r = 0$ for all $r > L$.

## Build & Verify

```bash
lake build
lake env lean VerifyAxioms.lean
```

# Lean 4 Formalization — Paper 10 (Unconditional Sub-`0.040` Short-Interval Binary Goldbach)

Standalone `Init`-only Lean 4 (`v4.37.1`) formalization (zero Mathlib, zero `sorry`, zero custom axioms) covering the exact algebraic and rational theorems of Paper 10:

1. Fixed-modulus Guth--Maynard (*Annals of Mathematics*, Vol. 203, 2026, Theorem 1.1) three-state partition trichotomy, pairwise disjointness, and empty-branch pruning (`L >= T` prunes States 1 and 2; `L >= T - phi` prunes State 2).
2. Exact HLS--Huxley cusp dominance criterion (`0 < L < (10/11)(T - phi)`, peak saving `(1/12)(T - phi)` at `L = (5/6)(T - phi)`) and the pure-power `GM26_q` slope window (`7/10 < s < 4/5`).
3. Exact rational primal witness (`183/26000 > 0` at `phi = 1/26`, state `[2, 1, 2]`) proving that dropping State 1 (naive 2-state branching) is mathematically unsound.
4. Exact cofactor exclusion inequalities (`m' > d_3`, `m'' > d_4`, `m''' > d_5`) and prime-factor multiplicity disjointness (`Omega(n) = 3` vs `4` vs `5` vs `>= 6`) for tree-disjoint sieve recovery (`U1` and `U2`).
5. Exact rational `MM-T3-GM26` Vinogradov--Korobov diagonal slack soundness and witnesses for audited `[mega]` runs.
6. Exact rational two-factor short-interval binary Goldbach exponents (`theta = 2 * theta_1 * phi`) strictly beating `1/25 = 0.040`, Paper 9 (`7/170`), `1/20`, and Grimmelt (`7/120`).

## Verify

```bash
lake build
lake env lean VerifyAxioms.lean
```

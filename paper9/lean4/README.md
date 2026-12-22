# Lean 4 Formalization — Paper 9 (Sub-$1/20$ Short-Interval Binary Goldbach)

Standalone `Init`-only Lean 4 (`v4.37.1`) formalization (zero Mathlib, zero `sorry`, zero custom axioms) covering the exact algebraic and rational theorems of Paper 9:

1. Mixed-monomial trilinear dual-LP (`MM-T3`) soundness inequalities, VK diagonal slack bounds, and exact rational witnesses for the tightest audited Track 1 (unconditional) and Track 3 (conditional on `arXiv:2507.08296v2`) headline boxes.
2. Regression theorem proving the CGL `max`-vs-`min` trap (`phi = 1/25, L = (31/100, 25/100, 44/100), mons = [(3,0,0), (0,4,0), (0,0,2)]`).
3. Tripartition Harman–Watt–Wong (2004) Type-$\mathrm{I}_2$ (`split = 4`) exponent identities and an exact rational `HWW-5` witness.
4. Reversed-Buchstab $V_3$ exact $m' > 1$ exclusion inequality.
5. Peer-reviewed Guth–Maynard (*Annals of Mathematics*, 2026) outer-factor theorems: unconditional localized asymptotic exponent $17/90 < 7/36$ (exact gain $1/180$), zero-density threshold $17/30 < 7/12$, and exact $L^1$ Type-I invariance algebra.
6. All Paper 9 two-factor binary Goldbach exponents ($\theta = 2\theta_1\phi$) strictly beating $1/20$ and $7/120$.

## Verify

```bash
lake build
lake env lean VerifyAxioms.lean
```

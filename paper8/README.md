# Paper 8 — Reproducibility Supplement

**Paper:** *Breaking Grimmelt's $7/120$ Short-Interval Binary Goldbach Threshold via Fixed-Modulus Harman–Watt–Wong Type-$\mathrm{I}_2$, Zero-$q$-Loss Chen–Gupta–Li Collapse, and Multilinear Buchstab Sieving*  
**Author:** Amir Hossein Vahedi (Independent Researcher)  
**ORCID:** [0009-0006-4036-7052](https://orcid.org/0009-0006-4036-7052)  
**Contact:** `work.vahedi@gmail.com`  
**GitHub:** [https://github.com/canoir](https://github.com/canoir)

## Quick Run

```bash
bash reproduce.sh
```

Requires Python 3 standard library and `g++` (C++17) only. Zero external Python packages, zero Monte Carlo, zero midpoint heuristics. Reproduces:
- Exact `fractions.Fraction` proofs (Zero-$q$-Loss CGL collapse, Near-$\phi$ HLS Collar Lemma, `B-CGL(1/18) = 31/252`, fixed-$q$ HWW 2004 Theorem 1 exponent algebra, `T3-CGL` witnesses, and Egyptian-fraction $m$-linear criterion).
- Full 100% deterministic outward-safe box-certification matrices for all three tracks (Unconditional `Hux + HWW`, Conditional `CGL`-only, Conditional `CGL + HWW`).
- Independent exact Python `fractions.Fraction` boundary-box re-audits (including direct Bland-rule 3D simplex LP verification).

Precomputed certified outputs are stored in `tables/frontier8_results.json` and `tables/frontier8_hww_results.json`.

## Lean 4 Formalization

See `lean4/` (standalone `Init`-only Lean 4 `v4.37.1`, zero Mathlib, zero `sorry`, zero custom axioms):

```bash
cd lean4
lake build
lake env lean VerifyAxioms.lean
```

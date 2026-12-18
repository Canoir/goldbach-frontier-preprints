# Paper 4 — Reproducibility Supplement

**Paper:** *Rectangular Exterior-Power Cartier Rank Collapse, Universal Nilpotency, and Global Zero Unit-Root Slopes for $\mathbb{F}_{p^r}[T^p]$-Cosets*  
**DOI:** [10.5281/zenodo.25397950](https://doi.org/10.5281/zenodo.25397950) (Concept: [10.5281/zenodo.25397949](https://doi.org/10.5281/zenodo.25397949))  
**Author:** Amir Hossein Vahedi (Independent Researcher)  
**ORCID:** [0009-0006-4036-7052](https://orcid.org/0009-0006-4036-7052)  
**Contact:** `work.vahedi@gmail.com`  
**GitHub:** [https://github.com/canoir](https://github.com/canoir)

## Quick Run

```bash
bash reproduce.sh
```

Pure Python 3 standard library (`json`, `random`, `time`, `itertools`, `pathlib`) — no external packages or compilers required. Outputs are written to `tables/paper4_verification.json`.

## Machine-Verified Lean 4 Proof (`lean4/`)

Core algebraic theorems (Lemma 2.1, Frobenius shift equivariance, rectangular matrix-polynomial identification, kernel degree cancellation & linear independence, field-general pigeonhole rank collapse, **Theorem 1.1(2)**, **Theorem 1.5(1)**, and **Theorem 1.2** nilpotency/semilinear vanishing) are formally verified in standalone Lean 4 (`v4.37.1`, `Init`-only, zero Mathlib, zero `sorry`, standard axioms only):

```bash
cd lean4 && lake build && lake env lean VerifyAxioms.lean
```

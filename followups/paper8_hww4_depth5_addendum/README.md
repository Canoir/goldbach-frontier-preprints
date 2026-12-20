# Paper 8 v2 Certified Addendum — Reproducibility Supplement

**Addendum:** *Certified Addendum to Paper 8: Fixed-Modulus `HWW-4`/`HWW-5` Depth-5 Buchstab Transfer, Breaking `21/380` Unconditionally and Crossing the `1/20` Short-Interval Binary Goldbach Barrier*  
**Author:** Amir Hossein Vahedi (Independent Researcher) · ORCID: [0009-0006-4036-7052](https://orcid.org/0009-0006-4036-7052)  
**Parent Preprint (Paper 8 v1):** [10.5281/zenodo.25428394](https://doi.org/10.5281/zenodo.25428394) (Concept DOI: `10.5281/zenodo.25428393`)

## Contents
- `addendum.tex`, `references.bib`, `addendum.pdf` — self-contained AMS-LaTeX addendum
- `tables/frontier9_results.json` (v1 `[hi]`, `244/244` exact `Fraction` audits) & `tables/frontier9_v2_results.json` (v2 `[ultra]`, `384/384` exact `Fraction` audits)
- `verify_frontier9.py`, `verify_frontier9_v2.py`, `reproduce.sh`
- `lean4_paper8/` — standalone `Init`-only Lean 4 (`v4.37.1`, zero Mathlib, zero `sorry`, **21 verified theorems**)

## Run Lean 4 Verification
```bash
cd lean4_paper8
lake build
lake env lean VerifyAxioms.lean
```

# Reproducibility Package — Paper 3

**Manuscript:** *Fixed-Modulus Gallagher Duality for Short-Interval Goldbach Representations and Bilinear Type-II Limits of Guth--Maynard Large-Value Estimates*  
**Author:** Amir Hossein Vahedi (Independent Researcher)  
**Email:** `work.vahedi@gmail.com`  
**ORCID:** `https://orcid.org/0009-0006-4036-7052`  
**GitHub:** `https://github.com/canoir`

## Contents

- `gallagher_duality_exponents.py`: Exact `fractions.Fraction` verification of Table 1 (Perelli--Pintz $(7/12, 1/3, 7/36)$, Tier 1 $(4/7, 2/7, 8/49)$, Tier 2 $(17/30, 4/15, 34/225)$, polylogarithmic-$q$ transfer $21/40 \to 7/120$ and $13/25 \to 13/225$) and Table 2 (Quasi-GRH$(\Theta)$ phase diagram crossovers $\Theta \in \{3/4, 5/7, 7/10, 4/5\}$ and all 7 landmark rows).
- `gm_bilinear_obstruction.py`: Exact rational verification of the four-branch continuous-$\nu$ dominance identity $E_{\mathrm{GM}}(\sigma) - E_{\mathrm{cl}}(\sigma) \ge 0$ (zeros $\{1/2, 3/4, 4/5, 1\}$), exact closed-form rational pinch points at $\phi = 1/18$ ($\alpha = 8/93$ for HLS, $\alpha = 16/135$ for both Huxley and Guth--Maynard, perturbation check at $8/93 + \epsilon$, base-$Y$ witness at $\alpha = 0.119$), and zero-discretization exact 2D piecewise-linear LP solver reproducing all 9 rows of Table 3 across $\phi \in [1/18, 1/7]$.
- `verify_paper3.py`: Independent verification suite asserting every rational identity, witness, and exact LP count in the manuscript and writing `tables/paper3_summary.json`.
- `reproduce.sh`: Single-command end-to-end reproduction script (zero external dependencies beyond the Python 3 standard library).
- `tables/`: Generated JSON verification tables.

## Requirements

- Python 3.10+ (standard library only; no third-party packages required)

## Single-Command Reproduction

```bash
bash reproduce.sh
```

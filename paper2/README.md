# Reproducibility Package — Paper 2

**Manuscript:** *Variational Linear-Sieve Weights for Chen's $(1+\alpha)$ Problem Under Elliott--Halberstam, Ford--Maynard Polytope Thresholds for Binary Goldbach, and Non-Archimedean Obstructions to $\vartheta = 5/8$*  
**Author:** Amir Hossein Vahedi (Independent Researcher)  
**Email:** `work.vahedi@gmail.com`  
**ORCID:** `https://orcid.org/0009-0006-4036-7052`  
**GitHub:** `https://github.com/canoir`

## Contents

- `ford_maynard_polytope.py`: Exact `fractions.Fraction` verification of the Ford--Maynard asymptotic polytope thresholds across all 10 finite Type~I landmarks (including continuity/jump-discontinuity classification at $\gamma = 153/256$, $66/107$, $5/8$, and $2/3$), Ford--Maynard Theorem 2.6 and 2.7(a) benchmark cross-checks, and both refined quadrature and 100% deterministic outer-interval certification of $C^-(\gamma, 0.440, 0.120) > 0$ for all $\gamma \ge 1/2$.
- `chen_variational_sieve.py`: High-precision positive-term Buchstab solver for the linear-sieve functions $f(s), F(s)$ ($h = 10^{-4}$), Halberstam--Richert Chen $(1+2)$ sanity check ($2L = 0.68952$), switching-free linear-EH Theorem 3.1 ($\alpha_{\min} = 1.26745$, certified witness $u_\alpha = 0.2111, \beta = 0.188$), all 15 certified $L > 0$ Table 1 witnesses across $\gamma \in \{1/2, 153/256, 66/107, 5/8, 2/3, 3/4, 1-\varepsilon\}$, exact pure-switching parity tie $T_1(1, \beta) = 2 I_2(\beta)$, 4D even-order overshoot integrals on $a_n^+$, and exact rational verification of the non-Archimedean Pascadi obstruction ($\frac{66}{107} - \frac{153}{256} = \frac{525}{27392}$, $\alpha_0 = \frac{32}{107}$).
- `verify_paper2.py`: Independent verification suite asserting every numerical and rational claim in the manuscript and writing `tables/paper2_summary.json`.
- `reproduce.sh`: Single-command end-to-end reproduction script (zero external dependencies beyond the Python 3 standard library).
- `tables/`: Generated JSON verification tables.

## Requirements

- Python 3.10+ (standard library only; no third-party packages required)

## Single-Command Reproduction

```bash
bash reproduce.sh
```

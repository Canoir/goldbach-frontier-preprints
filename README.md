# Goldbach Frontier Preprints & Reproducibility Suites

[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--4036--7052-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0006-4036-7052)
[![Paper 1 DOI](https://img.shields.io/badge/Paper_1_DOI-10.5281%2Fzenodo.25382725-blue)](https://doi.org/10.5281/zenodo.25382725)
[![Paper 2 DOI](https://img.shields.io/badge/Paper_2_DOI-10.5281%2Fzenodo.25382729-blue)](https://doi.org/10.5281/zenodo.25382729)
[![Paper 3 DOI](https://img.shields.io/badge/Paper_3_DOI-10.5281%2Fzenodo.25382731-blue)](https://doi.org/10.5281/zenodo.25382731)
[![License](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-green)](LICENSE)

Three self-contained open-access preprints—together with their compiled PDFs, LaTeX sources, and standalone C++17 / Python verification suites—studying the active algebraic, sieve-theoretic, and short-interval frontiers surrounding the Binary Goldbach Problem.

> **Epistemic Clarity:** None of these papers claims a proof of the Binary Goldbach Conjecture. Each paper establishes rigorous unconditional theorems, explicit conditional improvements (with every unrefereed preprint or conjectural hypothesis isolated transparently), and exact mathematical obstruction proofs explaining where current methods stop.

---

## Preprints Overview

| Paper | Title | PDF & Source | Zenodo Record (v1 / Concept DOI) | OpenAIRE | Epistemic Status | Reproduce |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Paper 1** | *Universal Mod-$p$ Norm-Discriminant Congruences, $3$-adic Rigidity, and Conditional Squarefree Densities in $\mathbb{F}_q[T^p]$-Cosets* | [`paper1/paper.pdf`](paper1/paper.pdf) (`25 pp.`) · [`paper.tex`](paper1/paper.tex) | [10.5281/zenodo.25382725](https://doi.org/10.5281/zenodo.25382725) / [`25382724`](https://doi.org/10.5281/zenodo.25382724) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25382725) | **100% Unconditional** | `cd paper1 && bash reproduce.sh` |
| **Paper 2** | *Variational Linear-Sieve Weights for Chen's $(1+\alpha)$ Problem Under Elliott–Halberstam, Ford–Maynard Polytope Thresholds for Binary Goldbach, and Non-Archimedean Obstructions to $\theta = 5/8$* | [`paper2/paper.pdf`](paper2/paper.pdf) (`21 pp.`) · [`paper.tex`](paper2/paper.tex) | [10.5281/zenodo.25382729](https://doi.org/10.5281/zenodo.25382729) / [`25382728`](https://doi.org/10.5281/zenodo.25382728) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25382729) | Unconditional variational/obstruction theorems + explicit EH / RP / RH conditionals | `cd paper2 && bash reproduce.sh` |
| **Paper 3** | *Fixed-Modulus Gallagher Duality for Short-Interval Goldbach Representations and Bilinear Type-II Limits of Guth–Maynard Large-Value Estimates* | [`paper3/paper.pdf`](paper3/paper.pdf) (`19 pp.`) · [`paper.tex`](paper3/paper.tex) | [10.5281/zenodo.25382731](https://doi.org/10.5281/zenodo.25382731) / [`25382730`](https://doi.org/10.5281/zenodo.25382730) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25382731) | Unconditional Gallagher reduction & bilinear obstruction + conditional thresholds | `cd paper3 && bash reproduce.sh` |

---

## Key Contributions by Paper

### Paper 1 — Function Fields & Characteristic-$p$ Rigidity ([`paper1/`](paper1/))
- **Universal Mod-$p$ Norm-Discriminant Congruence:** Elementary polynomial proof of Anderson's Cartier commutation combined with an $r$-fold single-prime Cartier factorization proving $\sum_{\deg g < \lceil n/p \rceil} N_{\mathbb{F}_{p^r}/\mathbb{F}_p}(\operatorname{disc}(f_0 + g^p)) \equiv 0 \pmod{p}$ for every odd prime $p$, every $\mathbb{F}_{p^r}$, and every $n \ge 2$.
- **Exact $3$-adic Rigidity vs. $\ell$-adic Cohomology:** Proves universal $S(f_0) \equiv 0 \pmod{3}$ in characteristic $3$ (via Pellet's formula and quadratic vanishing on square-derivative cosets), contrasts exponential Orlik–Solomon Betti decay against characteristic-$3$ Hasse–Witt exterior-power vanishing, and proves Katz's congruence $P_{f_0}(T) \equiv 1 \pmod{3}$ for $2 \le n \le 16$.
- **Unconditional Conditional Squarefree Density:** Proves for every odd $q = p^r$ that squarefree density conditioned on $f'$ squarefree equals $\prod_P (1 - |P|^{-1}(|P|+1)^{-1}) + O_q((\log n)^{-1})$, handling $p = 3$ via quadratic elimination over $\mathbb{F}_q(T^3)$.
- **Verification:** Exhaustive C++17 computations over $\mathbb{F}_3[T]$ ($n \le 16$), $\mathbb{F}_9[T]$ ($n \le 8$), and $\mathbb{F}_5[T]$ ($n \le 9$).

### Paper 2 — Sieve Weights, Polytope Thresholds & Parity Obstructions ([`paper2/`](paper2/))
- **Global Variational Optimality for $(1+\alpha)$:** Proves uniqueness and optimality of the two-step linear-sieve weight $w^*(t) = \frac{1}{2}\mathbf{1}_{[\beta, u_\alpha]} + \mathbf{1}_{(u_\alpha, 1/2]}$, improving Li–Liu's Elliott–Halberstam bound $(1+1.4)$ to **$(1+1.2675)$** without switching (**$(1+1.2270)$** with matched switching), plus an algebraic parity-tie and composite-overshoot proof explaining why $\alpha > 1.22$ resists linear Type I weights.
- **Non-Archimedean Obstruction to $\theta = 5/8$:** Proves that for Binary Goldbach shifts ($a = N$), finite-place Ramanujan–Petersson defects dominate the Archimedean Selberg defect throughout Lichtman's sieve—so Selberg's Eigenvalue Conjecture alone gives zero gain over $153/256$ or $3.3907$, while finite-place RP at $p \mid N$ transfers Pascadi's $3.20254$ factor directly to Goldbach (with intermediate shift crossover $\alpha_0 = 32/107$).
- **Deterministic Ford–Maynard Polytope Thresholds:** Maps all eleven Goldbach Type I landmarks (exposing a jump discontinuity at $153/256$ vs. continuous window $[1/5, 1/3]$ at $66/107$ and $5/8$) and certifies $C^-(\gamma, 0.440, 0.120) \ge 0.00348 > 0$ uniformly for $\gamma \ge 1/2$ using $100\%$ deterministic interval arithmetic.
- **Short-Window Parity Breaking vs. Pointwise Wall:** Applies Guth–Maynard ($A = 30/13$) to break the $2\log 2$ parity barrier on short-window averages down to $H \ge X^{2/15+\varepsilon}$ unconditionally ($H/(\log X)^3 \to \infty$ under RH), alongside a four-line unconditional pointwise sieve-majorant obstruction.

### Paper 3 — Short-Interval Goldbach & Guth–Maynard Bilinear Limits ([`paper3/`](paper3/))
- **Fixed-Modulus Gallagher Duality:** Self-contained reduction converting any fixed-modulus zero-density exponent $A_{\max} \in [2, 12/5]$ (via Gevrey-$2$ smoothing and Gallagher's log-free bound) to full and localized short-interval Goldbach asymptotics—recovering Perelli–Pintz ($1/3, 7/36$) unconditionally, reaching **$2/7, 8/49$** (Tier 1) and **$4/15, 34/225$** (Tier 2) conditional on `arXiv:2507.08296v2`, and yielding a $3\times$-sharper piecewise Quasi-GRH phase diagram.
- **Unconditional Bilinear Type-II Obstruction:** Proves a four-branch dominance identity showing Guth–Maynard large-value bounds are dominated by Montgomery–Huxley everywhere over continuous lengths, and—via exact integer-power piecewise-linear optimization—produces **strictly zero enlargement** of the fixed-$q$ bilinear Type-II range across all $\phi \in [1/18, 1/14]$ (with closed-form rational endpoints $8/93$ and $16/135$ at $\phi = 1/18$), before turning on at $\phi = 1/13$.

---

## Quickstart Verification

```bash
# Paper 1 (requires g++ with C++17 and python3)
cd paper1 && bash reproduce.sh

# Paper 2 (requires python3)
cd ../paper2 && bash reproduce.sh

# Paper 3 (requires python3)
cd ../paper3 && bash reproduce.sh
```

Each folder includes [`README.md`](paper1/README.md), machine-verified JSON summary tables under `tables/`, and `verify_paper*.py` checks matching every numerical claim in the manuscripts.

---

## Citation

Use GitHub's **"Cite this repository"** button (backed by [`CITATION.cff`](CITATION.cff)) or cite the individual Zenodo preprints:

```bibtex
@misc{vahedi2026_fq_cosets,
  author       = {Vahedi, Amir Hossein},
  title        = {Universal Mod-$p$ Norm-Discriminant Congruences, $3$-adic Rigidity, and Conditional Squarefree Densities in $\mathbb{F}_q[T^p]$-Cosets},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25382725},
  url          = {https://doi.org/10.5281/zenodo.25382725}
}

@misc{vahedi2026_variational_sieve,
  author       = {Vahedi, Amir Hossein},
  title        = {Variational Linear-Sieve Weights for Chen's $(1+\alpha)$ Problem Under Elliott--Halberstam, Ford--Maynard Polytope Thresholds for Binary Goldbach, and Non-Archimedean Obstructions to $\theta = 5/8$},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25382729},
  url          = {https://doi.org/10.5281/zenodo.25382729}
}

@misc{vahedi2026_gallagher_gm,
  author       = {Vahedi, Amir Hossein},
  title        = {Fixed-Modulus Gallagher Duality for Short-Interval Goldbach Representations and Bilinear Type-II Limits of Guth--Maynard Large-Value Estimates},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25382731},
  url          = {https://doi.org/10.5281/zenodo.25382731}
}
```

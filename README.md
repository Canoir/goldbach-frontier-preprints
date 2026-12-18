# Goldbach Frontier Preprints & Reproducibility Suites

[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--4036--7052-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0006-4036-7052)
[![Paper 1 DOI](https://img.shields.io/badge/Paper_1_DOI-10.5281%2Fzenodo.25382725-blue)](https://doi.org/10.5281/zenodo.25382725)
[![Paper 2 v2 DOI](https://img.shields.io/badge/Paper_2_v2_DOI-10.5281%2Fzenodo.25398430-blue)](https://doi.org/10.5281/zenodo.25398430)
[![Paper 3 v2 DOI](https://img.shields.io/badge/Paper_3_v2_DOI-10.5281%2Fzenodo.25398574-blue)](https://doi.org/10.5281/zenodo.25398574)
[![Paper 4 DOI](https://img.shields.io/badge/Paper_4_DOI-10.5281%2Fzenodo.25397950-blue)](https://doi.org/10.5281/zenodo.25397950)
[![License](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-green)](LICENSE)

Four self-contained open-access preprints and two certified v2 follow-up addenda—together with their compiled PDFs, LaTeX sources, and standalone C++17 / Python verification suites—studying the active algebraic, sieve-theoretic, and short-interval frontiers surrounding the Binary Goldbach Problem.

> **Epistemic Clarity:** None of these papers claims a proof of the Binary Goldbach Conjecture. Each paper establishes rigorous unconditional theorems, explicit conditional improvements (with every unrefereed preprint or conjectural hypothesis isolated transparently), and exact mathematical obstruction proofs explaining where current methods stop.

---

## Preprints Overview

| Paper | Title | PDF & Source | Zenodo Record (Latest / Concept DOI) | OpenAIRE | Epistemic Status | Reproduce |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Paper 1** | *Universal Mod-$p$ Norm-Discriminant Congruences, $3$-adic Rigidity, and Conditional Squarefree Densities in $\mathbb{F}_q[T^p]$-Cosets* | [`paper1/paper.pdf`](paper1/paper.pdf) (`25 pp.`) · [`paper.tex`](paper1/paper.tex) | [10.5281/zenodo.25382725](https://doi.org/10.5281/zenodo.25382725) / [`25382724`](https://doi.org/10.5281/zenodo.25382724) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25382725) | **100% Unconditional** | `cd paper1 && bash reproduce.sh` |
| **Paper 2 (v2)** | *Variational Linear-Sieve Weights for Chen's $(1+\alpha)$ Problem Under Elliott–Halberstam, Ford–Maynard Polytope Thresholds for Binary Goldbach, and Non-Archimedean Obstructions to $\theta = 5/8$* (+ $g_{3/2}$ Addendum) | [`paper2/paper.pdf`](paper2/paper.pdf) (`21 pp.`) + [`addendum.pdf`](followups/paper2_weighted_mobius_existence/addendum.pdf) (`4 pp.`) | v2: [10.5281/zenodo.25398430](https://doi.org/10.5281/zenodo.25398430) / [`25382728`](https://doi.org/10.5281/zenodo.25382728) (v1: [`25382729`](https://doi.org/10.5281/zenodo.25382729)) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25398430) | Unconditional variational/obstruction & $g_{3/2}$ theorems + explicit EH / RP / RH conditionals | `cd paper2 && bash reproduce.sh` |
| **Paper 3 (v2)** | *Fixed-Modulus Gallagher Duality for Short-Interval Goldbach Representations and Bilinear Type-II Limits of Guth–Maynard Large-Value Estimates* (+ Two-Channel Addendum) | [`paper3/paper.pdf`](paper3/paper.pdf) (`19 pp.`) + [`addendum.pdf`](followups/paper3_exact_critical_threshold/addendum.pdf) (`4 pp.`) | v2: [10.5281/zenodo.25398574](https://doi.org/10.5281/zenodo.25398574) / [`25382730`](https://doi.org/10.5281/zenodo.25382730) (v1: [`25382731`](https://doi.org/10.5281/zenodo.25382731)) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25398574) | Unconditional Gallagher reduction & bilinear obstruction + conditional thresholds | `cd paper3 && bash reproduce.sh` |
| **Paper 4** | *Rectangular Exterior-Power Cartier Rank Collapse, Universal Nilpotency, and Global Zero Unit-Root Slopes for $\mathbb{F}_{p^r}[T^p]$-Cosets* | [`paper4/paper.pdf`](paper4/paper.pdf) (`15 pp.`) · [`paper.tex`](paper4/paper.tex) | [10.5281/zenodo.25397950](https://doi.org/10.5281/zenodo.25397950) / [`25397949`](https://doi.org/10.5281/zenodo.25397949) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25397950) | **100% Unconditional** | `cd paper4 && bash reproduce.sh` |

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

### Paper 4 — Rectangular Exterior-Power Cartier Collapse & Universal Nilpotency ([`paper4/`](paper4/))
- **Rectangular Cartier Rank Collapse for All Primes $p \ge 2$:** Whenever $Q \in \operatorname{im}(d/dY)$ has degree $M \le pd - 2$, every rectangular Cartier block $C_{d+k_1, d+k_2}^{(p)}(Q_S)$ with $k_1 \ge k_2 \ge 0$ inherits an explicit $(k_1+1)$-dimensional kernel, dropping its rank to $\le d - 2 - (k_1 - k_2) \le d - 2 < d - 1$ and annihilating every diagonal and sub-diagonal exterior-power block of $\Psi_D^{(p)}$ without squarefree or genericity hypotheses.
- **Universal Nilpotency & Semilinear $\mathbb{F}_{p^r}$-Vanishing:** Proves $\Psi_D^{(p)}$ is strictly block upper-triangular and nilpotent of index $\le L_{\mathrm{tight}} + 1$, forcing $\Psi_D^{(q)} = (\Psi_D^{(p)})^r = \mathbf{0}$ whenever $r > L_{\mathrm{tight}}$ (certified at $n = 14$ over $\mathbb{F}_9[T]$).
- **Complete Affirmative Resolution of Paper 1 Question 3.1:** Applies Katz's mod-$p$ zeta congruence to $X_{f_0}: z^2 = D(u)$ over $\mathbb{F}_{3^r}$ to prove $P_{f_0/\mathbb{F}_{3^r}}(T) \equiv 1 \pmod 3$ for every $r \ge 1$, every $n \ge 2$, and every generic coset, ruling out non-trivial mod-$3$ Frobenius cubes at all degrees.
- **Equivariant Teichmüller Kummer Theorem for Odd $p \ge 3$:** Isolates $\Psi_D^{(p)}$ in the $z^{p-3}$ eigenspace of $z^{p-1} = D(u)$, proving $L(\mathbb{A}^d_{\mathbb{F}_q}, \mathcal{L}_{\omega \circ N_{\mathbb{F}_q/\mathbb{F}_p}(D)}; T) \equiv 1 \pmod{\mathfrak{p}}$ and $S_r(f_0; \omega) \equiv 0 \pmod{\mathfrak{p}}$ for every odd $p \ge 3$, every $q = p^r$, and every $n \ge 2$, while exhibiting explicit $\mathbb{F}_5[T]$ ($n=6$) and $\mathbb{F}_7[T]$ ($n=8$) counterexamples for $\chi_2$.
- **Sharp Boundary Factorization at $M = pd$:** Even at the threshold $M = pd$, strictly sub-diagonal blocks ($k_1 > k_2$) collapse below $d-1$, forcing $\det(1 - T\Psi_D^{(p)}) = \prod_{k \ge 0} \det(1 - T\Psi_D^{(p)}|_{U_k \to U_k})$.
- **Machine-Verified Lean 4 Formalization ([`paper4/lean4/`](paper4/lean4/)):** Pure Lean 4 (`v4.37.1`, `Init`-only, zero external dependencies, zero `sorry`, standard axioms only) machine-verifies 12 core theorems over arbitrary commutative fields, including Lemma 2.1, rectangular matrix-polynomial identification, kernel degree cancellation & linear independence, field-general pigeonhole rank collapse, **Theorem 1.1(2)**, **Theorem 1.5(1)**, and **Theorem 1.2**.

---

## Certified Follow-Up Addenda (v2 Supplements)

- **Paper 2 v2 Addendum — Unique Optimal Linearly Weighted Möbius Sieve $g_{3/2}$ on $(2/5, 4/9)$ ([`followups/paper2_weighted_mobius_existence/`](followups/paper2_weighted_mobius_existence/)):**
  Proves in closed form (Theorem `thm:fm-g32`, [`addendum.pdf`](followups/paper2_weighted_mobius_existence/addendum.pdf), `4 pp.`, included in Zenodo v2 [10.5281/zenodo.25398430](https://doi.org/10.5281/zenodo.25398430)) that $4\nu > \theta$ truncates $g_\lambda(\mathbf{y}) = (-1)^{|\mathbf{y}|}(1 - \lambda|\mathbf{y}|_1)\mathbf{1}_{|\mathbf{y}|_1 < \theta}$ for $|\mathbf{y}| \ge 4$ and empties $k \ge 8$, forces $\lambda \ge 3/2$ at $(1/5,\dots,1/5)$, and yields exact pointwise non-positivity for every $2 \le k \le 7$ at $\lambda = 3/2$. Using **100% deterministic** interval arithmetic (zero Monte Carlo), $C^-_{\mathrm{det}}(\ge \frac{1}{2}, \theta, 1 - 2\theta)$ reaches **`+0.134210`** at $\theta = 0.4400$ (**38.5×** Paper 2 v1's `0.00348`) and remains certified positive through **$\theta = 0.4435$** ($\nu = 0.1130$, $C^-_{\mathrm{det}} \ge +0.003224 > 0$).
- **Paper 3 v2 Addendum — Exact Two-Channel Bifurcation of Fixed-Modulus Bilinear Type-II Ranges ([`followups/paper3_exact_critical_threshold/`](followups/paper3_exact_critical_threshold/)):**
  Maps the full fixed-$q$ Guth–Maynard vs. Huxley phase diagram ([`addendum.pdf`](followups/paper3_exact_critical_threshold/addendum.pdf), `4 pp.`, included in Zenodo v2 [10.5281/zenodo.25398574](https://doi.org/10.5281/zenodo.25398574)): resolves **Channel 1 ($D_2$ global onset)** at exact rational threshold $\phi_c^{(D_2)} = \frac{7}{92}$ ($\alpha_c = \frac{17}{92}$, pinch $(\frac{12}{17}, \frac{11}{15})$ with $r = \frac{25}{46}$ vs. Huxley excess $+1/184$ at $(\frac{49}{68}, \frac{3}{4})$) and a complete dead zone $[1/16, 7/92)$ with `0` new GM points across 23 slices; and reveals **Channel 2**—four localized non-monotonic $D_1$ re-entrant quantization islands strictly below $\phi = \frac{1}{2m}$ iff $8 \le m \le 11$ (exact rational surplus $\frac{m-7}{10m}$, peaking at $\phi = 1/18$ with margin $+1/45$, tying $1/2$ at $m=7$ and $m=12$, and vanishing at every exact $\phi = 1/(2m)$ slice).

---

## Quickstart Verification

```bash
# Paper 1 (requires g++ with C++17 and python3)
cd paper1 && bash reproduce.sh

# Paper 2 (requires python3)
cd ../paper2 && bash reproduce.sh

# Paper 3 (requires python3)
cd ../paper3 && bash reproduce.sh

# Paper 4 (requires python3)
cd ../paper4 && bash reproduce.sh

# Paper 4 Lean 4 proof (requires Lean 4 v4.37.1, Init-only, zero Mathlib)
cd lean4 && lake build && lake env lean VerifyAxioms.lean && cd ..

# Paper 2 v2 Weighted Mobius Addendum (requires python3)
cd ../followups/paper2_weighted_mobius_existence && bash reproduce.sh

# Paper 3 v2 Two-Channel Bifurcation Addendum (requires python3)
cd ../followups/paper3_exact_critical_threshold && bash reproduce.sh
```

Each folder includes documentation (`README.md` or `ADDENDUM.md`), machine-verified JSON summary tables under `tables/`, and standalone Python verification checks matching every numerical claim in the manuscripts.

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
  version      = {v2},
  doi          = {10.5281/zenodo.25398430},
  url          = {https://doi.org/10.5281/zenodo.25398430}
}

@misc{vahedi2026_gallagher_gm,
  author       = {Vahedi, Amir Hossein},
  title        = {Fixed-Modulus Gallagher Duality for Short-Interval Goldbach Representations and Bilinear Type-II Limits of Guth--Maynard Large-Value Estimates},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25398574},
  url          = {https://doi.org/10.5281/zenodo.25398574}
}

@misc{vahedi2026_cartier_collapse,
  author       = {Vahedi, Amir Hossein},
  title        = {Rectangular Exterior-Power Cartier Rank Collapse, Universal Nilpotency, and Global Zero Unit-Root Slopes for $\mathbb{F}_{p^r}[T^p]$-Cosets},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25397950},
  url          = {https://doi.org/10.5281/zenodo.25397950}
}
```

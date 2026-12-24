# Goldbach Frontier Preprints & Reproducibility Suites

[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--4036--7052-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0006-4036-7052)
[![Paper 1 DOI](https://img.shields.io/badge/Paper_1_DOI-10.5281%2Fzenodo.25382725-blue)](https://doi.org/10.5281/zenodo.25382725)
[![Paper 2 v2 DOI](https://img.shields.io/badge/Paper_2_v2_DOI-10.5281%2Fzenodo.25398430-blue)](https://doi.org/10.5281/zenodo.25398430)
[![Paper 3 v2 DOI](https://img.shields.io/badge/Paper_3_v2_DOI-10.5281%2Fzenodo.25398574-blue)](https://doi.org/10.5281/zenodo.25398574)
[![Paper 4 DOI](https://img.shields.io/badge/Paper_4_DOI-10.5281%2Fzenodo.25397950-blue)](https://doi.org/10.5281/zenodo.25397950)
[![Paper 5 DOI](https://img.shields.io/badge/Paper_5_DOI-10.5281%2Fzenodo.25407145-blue)](https://doi.org/10.5281/zenodo.25407145)
[![Paper 6 DOI](https://img.shields.io/badge/Paper_6_DOI-10.5281%2Fzenodo.25407368-blue)](https://doi.org/10.5281/zenodo.25407368)
[![Paper 7 DOI](https://img.shields.io/badge/Paper_7_DOI-10.5281%2Fzenodo.25407445-blue)](https://doi.org/10.5281/zenodo.25407445)
[![Paper 8 v2 DOI](https://img.shields.io/badge/Paper_8_v2_DOI-10.5281%2Fzenodo.25442569-blue)](https://doi.org/10.5281/zenodo.25442569)
[![Paper 9 DOI](https://img.shields.io/badge/Paper_9_DOI-10.5281%2Fzenodo.25519892-blue)](https://doi.org/10.5281/zenodo.25519892)
[![Paper 10 DOI](https://img.shields.io/badge/Paper_10_DOI-10.5281%2Fzenodo.25546739-blue)](https://doi.org/10.5281/zenodo.25546739)
[![Paper 11 DOI](https://img.shields.io/badge/Paper_11_DOI-10.5281%2Fzenodo.25608634-blue)](https://doi.org/10.5281/zenodo.25608634)
[![License](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-green)](LICENSE)

Eleven self-contained open-access preprints and three certified v2 follow-up addenda—together with their compiled PDFs, LaTeX sources, **seven standalone Lean 4 (`v4.37.1`, `Init`-only, `0`-`sorry`) formalizations**, and standalone C++17 / Python verification suites—studying the active algebraic, sieve-theoretic, and short-interval frontiers surrounding the Binary Goldbach Problem.

> **Epistemic Clarity:** None of these papers claims a proof of the Binary Goldbach Conjecture. Each paper establishes rigorous unconditional theorems, explicit conditional improvements (with every unrefereed preprint or conjectural hypothesis isolated transparently), and exact mathematical obstruction proofs explaining where current methods stop.

---

## Preprints Overview

| Paper | Title | PDF & Source | Zenodo Record (Latest / Concept DOI) | OpenAIRE | Epistemic Status | Reproduce |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Paper 1** | *Universal Mod-$p$ Norm-Discriminant Congruences, $3$-adic Rigidity, and Conditional Squarefree Densities in $\mathbb{F}_q[T^p]$-Cosets* | [`paper1/paper.pdf`](paper1/paper.pdf) (`25 pp.`) · [`paper.tex`](paper1/paper.tex) | [10.5281/zenodo.25382725](https://doi.org/10.5281/zenodo.25382725) / [`25382724`](https://doi.org/10.5281/zenodo.25382724) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25382725) | **100% Unconditional** | `cd paper1 && bash reproduce.sh` |
| **Paper 2 (v2)** | *Variational Linear-Sieve Weights for Chen's $(1+\alpha)$ Problem Under Elliott–Halberstam, Ford–Maynard Polytope Thresholds for Binary Goldbach, and Non-Archimedean Obstructions to $\theta = 5/8$* (+ $g_{3/2}$ Addendum) | [`paper2/paper.pdf`](paper2/paper.pdf) (`21 pp.`) + [`addendum.pdf`](followups/paper2_weighted_mobius_existence/addendum.pdf) (`4 pp.`) | v2: [10.5281/zenodo.25398430](https://doi.org/10.5281/zenodo.25398430) / [`25382728`](https://doi.org/10.5281/zenodo.25382728) (v1: [`25382729`](https://doi.org/10.5281/zenodo.25382729)) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25398430) | Unconditional variational/obstruction & $g_{3/2}$ theorems + explicit EH / RP / RH conditionals | `cd paper2 && bash reproduce.sh` |
| **Paper 3 (v2)** | *Fixed-Modulus Gallagher Duality for Short-Interval Goldbach Representations and Bilinear Type-II Limits of Guth–Maynard Large-Value Estimates* (+ Two-Channel Addendum) | [`paper3/paper.pdf`](paper3/paper.pdf) (`19 pp.`) + [`addendum.pdf`](followups/paper3_exact_critical_threshold/addendum.pdf) (`4 pp.`) | v2: [10.5281/zenodo.25398574](https://doi.org/10.5281/zenodo.25398574) / [`25382730`](https://doi.org/10.5281/zenodo.25382730) (v1: [`25382731`](https://doi.org/10.5281/zenodo.25382731)) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25398574) | Unconditional Gallagher reduction & bilinear obstruction + conditional thresholds | `cd paper3 && bash reproduce.sh` |
| **Paper 4** | *Rectangular Exterior-Power Cartier Rank Collapse, Universal Nilpotency, and Global Zero Unit-Root Slopes for $\mathbb{F}_{p^r}[T^p]$-Cosets* | [`paper4/paper.pdf`](paper4/paper.pdf) (`15 pp.`) · [`paper.tex`](paper4/paper.tex) | [10.5281/zenodo.25397950](https://doi.org/10.5281/zenodo.25397950) / [`25397949`](https://doi.org/10.5281/zenodo.25397949) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25397950) | **100% Unconditional** | `cd paper4 && bash reproduce.sh` |
| **Paper 5** | *Exact Higher-Dimensional Polytopes and Breaking $\theta = 4/9$ to $\theta = 9/20$ in the Anchored Ford–Maynard Prime-Producing Sieve* | [`paper5/paper.pdf`](paper5/paper.pdf) (`10 pp.`) · [`paper.tex`](paper5/paper.tex) | [10.5281/zenodo.25407145](https://doi.org/10.5281/zenodo.25407145) / [`25407144`](https://doi.org/10.5281/zenodo.25407144) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25407145) | **100% Unconditional** | `cd paper5 && bash reproduce.sh` |
| **Paper 6** | *Higher $p$-adic Frobenius Slopes, the Half-Slope Theorem, and Sharp Unit-Root Thresholds for Higher Teichmüller Twists on $\mathbb{F}_{p^r}[T^p]$-Cosets* | [`paper6/paper.pdf`](paper6/paper.pdf) (`9 pp.`) · [`paper.tex`](paper6/paper.tex) | [10.5281/zenodo.25407368](https://doi.org/10.5281/zenodo.25407368) / [`25407367`](https://doi.org/10.5281/zenodo.25407367) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25407368) | **100% Unconditional** | `cd paper6 && bash reproduce.sh` |
| **Paper 7** | *Beyond Fixed-Modulus Bilinear Type-II Limits: Unified $q$-Averaged Guth–Maynard Cusp Cascades and Fixed-Modulus Trilinear Shattering of the $[1/16, 7/92)$ Dead Zone* | [`paper7/paper.pdf`](paper7/paper.pdf) (`6 pp.`) · [`paper.tex`](paper7/paper.tex) | [10.5281/zenodo.25407445](https://doi.org/10.5281/zenodo.25407445) / [`25407444`](https://doi.org/10.5281/zenodo.25407444) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25407445) | Unconditional trilinear + explicit $q$-averaged conditionals | `cd paper7 && bash reproduce.sh` |
| **Paper 8 (v2)** | *Breaking Grimmelt's $7/120$ Short-Interval Binary Goldbach Threshold via Fixed-Modulus Harman–Watt–Wong Type-$\mathrm{I}_2$, Zero-$q$-Loss Chen–Gupta–Li Collapse, and Multilinear Buchstab Sieving* (+ `HWW-4`/`HWW-5` Depth-5 Addendum) | [`paper8/paper.pdf`](paper8/paper.pdf) (`15 pp.`) + [`addendum.pdf`](followups/paper8_hww4_depth5_addendum/addendum.pdf) (`6 pp.`) | v2: [10.5281/zenodo.25442569](https://doi.org/10.5281/zenodo.25442569) / [`25428393`](https://doi.org/10.5281/zenodo.25428393) (v1: [`25428394`](https://doi.org/10.5281/zenodo.25428394)) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25442569) | **Track 1: 100% Unconditional** (`21/388` in v2; `21/380` in v1) + Track 2 (CGL only) & Track 3 (CGL+HWW: `21/430 < 1/20` in v2) conditionals | `cd paper8 && bash reproduce.sh` |
| **Paper 9** | *Breaking the $1/20$ Short-Interval Binary Goldbach Barrier Unconditionally via Mixed-Monomial Trilinear Dual-LP Certification, Tripartition Harman–Watt–Wong Sieving, and Guth–Maynard Polylogarithmic Transfer* | [`paper9/paper.pdf`](paper9/paper.pdf) (`12 pp.`) · [`paper.tex`](paper9/paper.tex) | [10.5281/zenodo.25519892](https://doi.org/10.5281/zenodo.25519892) / [`25519891`](https://doi.org/10.5281/zenodo.25519891) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25519892) | **Track 1: 100% Unconditional** (`7/170` sieve, `21/500` pure D4, **`17/90` Guth–Maynard asympt.**) + Track 3 (cond. on `arXiv:2507.08296v2`: `7/190`) | `cd paper9 && bash reproduce.sh` |
| **Paper 10** | *Breaking the $1/25$ ($0.040$) Short-Interval Binary Goldbach Barrier Unconditionally via Guth–Maynard 2026 Three-State Branching and Prime-Factorization Tree-Disjoint Sieving* | [`paper10/paper.pdf`](paper10/paper.pdf) (`13 pp.`) · [`paper.tex`](paper10/paper.tex) | [10.5281/zenodo.25546739](https://doi.org/10.5281/zenodo.25546739) / [`25546738`](https://doi.org/10.5281/zenodo.25546738) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25546739) | **100% Unconditional throughout** (`3/76 ≈ 0.039474` full tree, `21/520 ≈ 0.040385` pure D4; zero preprints) | `cd paper10 && bash reproduce.sh` |
| **Paper 11** | *Reaching the $17/500$ ($0.034$) Short-Interval Binary Goldbach Threshold Unconditionally via $81$-State Quadrilinear Guth–Maynard Dual-LP Certification* | [`paper11/paper.pdf`](paper11/paper.pdf) (`12 pp.`) · [`paper.tex`](paper11/paper.tex) | [10.5281/zenodo.25608634](https://doi.org/10.5281/zenodo.25608634) / [`25608633`](https://doi.org/10.5281/zenodo.25608633) | [OpenAIRE](https://explore.openaire.eu/search/result?pid=10.5281/zenodo.25608634) | **100% Unconditional throughout** (**`17/500 = 0.034000` full**, `21/580 ≈ 0.036207` pure D4; zero preprints) | `cd paper11 && bash reproduce.sh` |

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

### Paper 5 — Higher-Dimensional Polytopes and Breaking $\theta = 4/9$ to $\theta = 9/20$ ([`paper5/`](paper5/))
- **Exact Emptiness Thresholds:** Proves for every $k \ge 2$ that the avoiding set $\mathcal{H}(\theta) \cap \mathbb{R}^k$ (closed forbidden interval $[\theta, 1-\theta]$) has exact emptiness threshold $\theta_k = \lfloor k/2 \rfloor / (2\lfloor k/2 \rfloor + 1)$, opening with positive $(k-1)$-dimensional measure for $\theta \in (\theta_k, 1/2)$ ($\theta_8 = \theta_9 = 4/9$, $\theta_{10} = \theta_{11} = 5/11$).
- **Single-Polytope Uniqueness on $(4/9, 5/11)$:** Exact rational two-phase simplex LP across all $72$ self-dual downward-closed $4$-subset ideals on $[8]$ proves that only one ideal is feasible on $(4/9, 5/11)$, so $\mathcal{H}(\theta) \cap \mathbb{R}^8$ and $\mathbb{R}^9$ are each a single convex polytope across $(4/9, 5/11)$.
- **Two-Slope No-Go & Breaking $\theta = 4/9$ to $\theta = 9/20$:** Proves $C^- \le -0.007074$ across the entire two-slope linear family at $\theta = 4/9$, certifies $\theta = 0.4490$ ($C^-_{\mathrm{det}} \ge +0.001508$) via two-step linear weights, and introduces pairwise constant-sum quadratic weights $\mathrm{AB}(a, b)$ on $\Delta_5$ proving universal admissibility on $(2/5, 9/20]$ and deterministically certifying **$\theta = 9/20 = 0.4500$** ($C^-_{\mathrm{det}} \ge +0.001372$, and $+0.001432$ with $g_4 = 1/3$, zero Monte Carlo).
- **Machine-Verified Lean 4 Formalization ([`paper5/lean4/`](paper5/lean4/)):** Pure Lean 4 (`v4.37.1`, `Init`-only, zero external dependencies, zero `sorry`, standard axioms only) machine-verifies 23 core theorems including `theorem_1_1_emptiness`, `theorem_1_1_witness`, subset-size collapse on $(4/9, 5/11)$, exhaustive avoidance and triple sum `2169/500` for $\mathbf{x}^*$, two-slope linear necessity, clipped-linear admissibility, exact $\Delta_5$ linear/quadratic invariants, continuous convexity for $\mathrm{AB}(0,7)$ and $\mathrm{AB}(-1/2,15/2)$, and `lemma_1_8_r4_augmentation`.

### Paper 6 — Higher $p$-adic Frobenius Slopes & Higher Teichmüller Twists ([`paper6/`](paper6/))
- **Universal Valuation Floor & Cyclotomic Ax–Katz:** Proves $v_{\mathfrak{p}}(S_m(f_0; \omega)) \ge 1 + v_p(m)$ for all odd $p$, $q = p^r$, $n \ge 2$, $m \ge 1$, together with $v_{\mathfrak{p}}(S(D/\mathbb{F}_q; \omega^j)) \ge r \max(0, \lceil d/M - j/(p-1) \rceil)$.
- **Half-Slope Theorem & Extended $p = 3$ Elimination:** Proves $v_{\mathfrak{p}}(S_1(f_0/\mathbb{F}_{p^r}; \omega)) \ge \lceil r/2 \rceil$ for $M \le (p-1)d$ (all Frobenius slopes $\ge 1/2$, $27 \mid S_3$ for $p = 3, n \le 6$) and unconditionally extends $v_3(S_1(f_0/\mathbb{F}_{27})) \ge 2$ to $2 \le n \le 12$, breaking sharply at $n = 14$.
- **Higher Twists $\omega^j$ ($2 \le j \le p-2$):** Isolates $\Psi_{D^j}^{(p)} = \Lambda_p^{(u)} \circ M_{D^j}$ in the $z^{p-2-j}$-eigenspace, proves the sharp unit-root threshold $jM < (p-1)d$ with $100\%$ unit-root non-vanishing on $d=1, jM_{\max} = p-1$ starting at $n_{\min}(p,j) = 1 + \lceil (p-1)/j \rceil$, and establishes $Q^j \in \operatorname{im}(d/dY) \iff (f_0')^j \in \operatorname{im}(d/dT)$.
- **Machine-Verified Lean 4 Formalization ([`paper6/lean4/`](paper6/lean4/)):** Pure Lean 4 (`v4.37.1`, `Init`-only, zero external dependencies, zero `sorry`, standard axioms only) machine-verifies 17 core theorems including `theorem_1_1_logderiv_valuation_floor`, `theorem_1_2_stickelberger_ax_katz_bound`, `theorem_1_2_lt_threshold_ge_r`, `theorem_1_3_half_slope_cyclic_pigeonhole`, `theorem_1_3_digit_shift_forces_s_eq_1`, `theorem_1_3_half_slope_contradiction`, `cor_1_4_girard_waring_valuation`, `theorem_1_6_equivariant_projector`, `theorem_1_7_degree_vanishing_nilpotency`, `theorem_1_7_deriv_image_equiv`, and `theorem_1_7_n_min_bounds`.

### Paper 7 — Unified $q$-Averaged Cusp Cascades & Trilinear Shattering ([`paper7/`](paper7/))
- **Unified $q$-Averaged LP & $k$-Cusp Cascade:** Maps all $q$-averaged normalizations onto $(\phi_{\mathrm{eff}}, \beta)$ whose $L^4$ constraint cancels $\beta$ identically; conditional on a hypothetical $q$-aspect Guth–Maynard bound, Gallagher-scaled heights ($\beta = \theta$) or volume weights ($\beta = 2\theta$) trigger an explicit $k$-cusp cascade $\phi_c(k, \beta) = ((3k-8) - (5k+8)\beta)/(5k^2 - 5k - 8)$, eliminating $[1/16, 7/92)$ and expanding the four $D_1$ islands to all $m \ge 8$.
- **Unconditional Fixed-$q$ Trilinear Shattering:** Exact `Fraction` Bland-rule 3D simplex LP certification proves that under $\min(r_1, r_2, r_3)$, Guth–Maynard strictly beats Huxley across $[1/16, 7/92)$, at $\phi = 1/18$, and down to $\phi = 1/20$ ($\phi = 1/22$ in T3-pure) on triples where every factor is bilinearly inadmissible for both methods, while $r_1 + r_2 + r_3$ fails across $0 < \phi < 1/5$ for $\alpha_i \ge 2\phi$.

### Paper 8 — Breaking Grimmelt's $7/120$ Short-Interval Binary Goldbach Threshold ([`paper8/`](paper8/))
- **Track 1 (100% Unconditional — Peer-Reviewed Theorems Only):** Transfers Harman–Watt–Wong (2004) Theorem 1 (with Kim–Sarnak $7/64$) into a multilinear Buchstab sieve via a Parseval-monotonicity character-twisted fundamental lemma and a three-regime small-prime Type-II lemma with zero $\phi$-headroom loss. Certifies $c_{\nu,\mathrm{det}}(1/19) = +0.0203 > 0$ (`[hi]` grid; standard grid `+0.0146` at `5/94`), giving **$H > X^{21/380 + \varepsilon} \approx X^{0.055263}$** unconditionally with Grimmelt's $\theta_1 = 21/40$ (beating $7/120 \approx 0.058333$; $X^{26/475 + \varepsilon}$ with Runbo Li's unrefereed $\theta_1 = 13/25$).
- **Track 2 (Conditional on Chen–Gupta–Li `arXiv:2507.08296` Only, Zero HWW):** Proves a zero-$q$-loss collapse for $\phi \le 4/9$ and $\nu \in [2/3, 1)$, lifting the bilinear endpoint at $\phi = 1/18$ from $16/135$ to $31/252$ and certifying $\phi_{\mathrm{a.a.}} = 5/94$ (`+0.0179`, giving $H > X^{21/376 + \varepsilon} \approx X^{0.055851}$, or $X^{13/235 + \varepsilon}$ with unrefereed $\theta_1 = 13/25$) without Kloosterman-sum or fourth-moment inputs. Under $L_{\mathrm{GM,p3}}$ alone, $c_{\nu,\mathrm{det}}(1/18) = +0.0282 > 0$.
- **Track 3 (Conditional Combined — CGL + Unconditional HWW):** Certifies pure Depth-4 positivity at $\phi = 1/20$ (`+0.0900`, `d4 = +0.0226`, $H > X^{21/400 + \varepsilon} = X^{0.0525}$ / $X^{13/250 + \varepsilon}$) and reaches $\phi_{\mathrm{a.a.}} = 3/62$ (`+0.0266`, giving **$H > X^{63/1240 + \varepsilon} \approx X^{0.050806}$**, or $X^{39/775 + \varepsilon} \approx X^{0.050323}$ with unrefereed $\theta_1 = 13/25$).
- **Exact Re-Audit & Machine-Verified Lean 4 Formalization ([`paper8/lean4/`](paper8/lean4/)):** Paper 8 v1 passed `384/384` outward-expanded exact Python `fractions.Fraction` boundary-box audits (including `30/30` direct Bland-rule 3D-LP exact matches) with `17` `Init`-only Lean 4 theorems; the v2 Certified Addendum extends verification with `628/628` Frontier 9 exact `Fraction` boundary-box audits (`244` in v1, `384` in v2), `30/30` direct Bland-rule 3D-LP matches (`0` failures), and **21 zero-`sorry` theorems** (standard axioms only) in [`paper8/lean4/GoldbachShortIntervals.lean`](paper8/lean4/GoldbachShortIntervals.lean) (`v4.37.1`, zero Mathlib).

### Paper 9 — Breaking the $1/20$ Short-Interval Binary Goldbach Barrier Unconditionally ([`paper9/`](paper9/))
- **Track 1 (100% Unconditional — Peer-Reviewed Theorems Only, $\theta_1 = 21/40$):** Introduces *Mixed-Monomial Trilinear Dual-LP Certification* (`MM-T3`) with a greedy set-cover bank of `303` unique mixed-monomial triples, ordered-box prime-product merging across Depth-2 through Depth-5 three-block partitions, tripartition Harman–Watt–Wong Type-$\mathrm{I}_2$ (`split = 4`), and reversed-Buchstab $V_3$ recovery. Pure Depth-4 sieving certifies $\phi_{\mathrm{a.a.}} = 1/25$ ($c_{\nu,\mathrm{det,D4}} = +0.0511 > 0$, **$H > X^{21/500 + \varepsilon} = X^{0.042000}$**); full recovery certifies $\phi_{\mathrm{a.a.}} = 2/51$ ($c_{\nu,\mathrm{det}} = +0.0388 > 0$), establishing unconditionally **$H > X^{7/170 + \varepsilon} \approx X^{0.041176}$** (**−29.4%** below Grimmelt's $7/120$).
- **Unconditional Localized Asymptotic Goldbach Record (Guth–Maynard 2026):** Transfers the peer-reviewed Guth–Maynard large-value theorem (*Ann. of Math.*, Vol. 203, No. 2, 2026, pp. 623–675) to polylogarithmic moduli $q \le (\log X)^B$ ($\theta_1 = 17/30$) and pairs it with Huxley's unconditional fixed-$q$ exponent $\gamma_0 = 1/3$ to prove **$H > X^{17/90 + \varepsilon} \approx X^{0.188889}$**, unconditionally beating Perelli–Pintz ($7/36 \approx 0.194444$) by exactly $1/180$. Also proves an exact $L^1$ Type-I invariance identity showing why Guth–Maynard large values alone do not lower the outer sieve exponent below Baker–Harman–Pintz's $21/40$.
- **Track 3 (Conditional on unrefereed `arXiv:2507.08296v2`):** Enforcing Chen–Gupta–Li as a single `max` dual-LP row (fixing a subtle two-row trap caught during audit) alongside unconditional HWW certifies pure Depth-4 positivity at $\phi = 2/55$ ($H > X^{21/550 + \varepsilon} \approx X^{0.038182}$) and full recovery at $\phi = 2/57$ ($H > X^{7/190 + \varepsilon} \approx X^{0.036842}$). Secondary values under Runbo Li's unrefereed $\theta_1 = 13/25$ are also reported (`26/625`, `52/1275`, `52/1375`, `52/1425`).
- **Exact Re-Audit & Machine-Verified Lean 4 Formalization ([`paper9/lean4/`](paper9/lean4/)):** Backed by **`2,143/2,143`** outward-expanded ($10^{10}$) exact Python `fractions.Fraction` box audits (`798` v1 + `1,345` v2 `[ultra]`), `69/69` direct Bland-rule 3D-LP matches, `23/23` exact primal–dual equalities, and **12 zero-`sorry` theorems** (standard axioms only) in [`paper9/lean4/GoldbachSubOneTwentieth.lean`](paper9/lean4/GoldbachSubOneTwentieth.lean) (`v4.37.1`, `Init`-only, zero Mathlib).

### Paper 10 — Breaking the $1/25$ ($0.040$) Short-Interval Binary Goldbach Barrier Unconditionally ([`paper10/`](paper10/))
- **100% Unconditional Throughout (Peer-Reviewed Inputs Only, $\theta_1 = 21/40$):** Resolves the fixed-modulus Guth–Maynard (*Ann. of Math.*, 2026, Thm. 1.1) inner-scale obstruction via **Three-State Mixed-Monomial Trilinear Dual-LP Certification (`MM-T3-GM26`, $3^3 = 27$ states)** over a $305$-triple set-cover bank (with an explicit rational primal witness `183/26000 > 0` proving State 1 is mandatory for soundness), coupled with **Buchstab prime-multiplicity decomposition ($\Omega(n) = 3 \sqcup \Omega(n) \ge 4$) and prime-factorization tree-disjoint recovery (`U1`+`U2`+`U3`)**.
- **Pure Depth-4 & Full-Recovery Sub-$0.040$ Records (`[mega]` grid):** Pure Depth-4 sieving certifies $\phi_{\mathrm{a.a.}} = 1/26$ ($c_{\nu,\mathrm{det,D4}} = +0.0044 > 0$, **$H > X^{21/520 + \varepsilon} \approx X^{0.040385}$**, overtaking Paper 9's full-recovery `7/170` with pure Depth-4 alone); full tree-disjoint recovery certifies $\phi_{\mathrm{a.a.}} = 4/105$ (`1/25 = 0.040000`, $+0.0449$), $2/53$ (`21/530`, $+0.0119$), $7/186$ (`49/1240`, $+0.0063$), and **$\phi_{\mathrm{a.a.}} = 5/133$** ($c_{\nu,\mathrm{det}} = +0.0044 > 0$), proving unconditionally **$H > X^{3/76 + \varepsilon} \approx X^{0.039474}$** (**−32.3%** below Grimmelt's $7/120$), tightly bracketed below by $\phi = 3/80$ (`63/1600 = 0.039375`) at $-0.0039$ (gap $3/30400 < 10^{-4}$).
- **Exact Re-Audit, Oracle & Lean 4 Formalization ([`paper10/lean4/`](paper10/lean4/)):** Backed by an all-true no-double-counting numerical oracle across $5$ interior boxes $\times$ $4$ forced-branch modes + `U2`, **`922/922`** outward-expanded ($10^{10}$) exact Python `fractions.Fraction` box audits across $10$ positive runs, `30/30` direct Bland-rule 3D-LP matches, `10/10` exact primal–dual equalities (worst VK $\le -0.100$), and **11 zero-`sorry` theorems** (standard axioms only) in [`paper10/lean4/GoldbachSubZeroPointZeroFour.lean`](paper10/lean4/GoldbachSubZeroPointZeroFour.lean) (`v4.37.1`, `Init`-only, zero Mathlib).

### Paper 11 — Reaching the $17/500$ ($0.034$) Short-Interval Binary Goldbach Threshold Unconditionally ([`paper11/`](paper11/))
- **Outer $\theta_1 = 21/40$ Pure-$L^1$ Obstruction (Theorem 2.1):** Exact rational primal witness `(343/1000, 26/125, 99/500, 99/500)` attaining `+41/1000 > 0` on `L = (34/100, 33/100, 33/100)` proves pure-$L^1$ large-value decoupling cannot bypass Baker–Harman–Pintz's $\theta_1 = 21/40$ without exponential-sum cancellation, even under Guth–Maynard (2026).
- **81-State Quadrilinear Dual-LP (`MM-T4-GM26`, $3^4 = 81$ states):** Keeps four distinct factors $A_0 A_1 A_2 B$ unmerged to preserve sub-cusp monomial lengths ($L_{\min,j} < \frac{10}{11}(T-\phi)$), backed by coordinatewise monotonicity of $S_3$ descending order statistics (100% outward-safe), an explicit 5D rational State-1 soundness trap (`+183/26000 > 0` in State `[2,1,2,0]`), a mined 67-tuple (`399` deduplicated $S_3$-expanded entries) set-cover bank covering `69.60%` (`5,007 / 7,194`) of uncovered 4D simplex cells, and all 5 outward-safe Buchstab sieve sites.
- **100% Unconditional `[mega]` Records (16-thread OpenMP bit-exact $\Delta = 0.0$, $\theta_1 = 21/40$):** Pure Depth-4 sieving certifies $\phi_{\mathrm{a.a.}} = 1/29$ ($c_{\nu,\mathrm{det,D4}} = +0.02432 > 0$, **$H > X^{21/580 + \varepsilon} \approx X^{0.036207}$**); full recovery certifies `1/30` (`7/200 = 0.035000`, $+0.06847$, exact `40.0%` below Grimmelt's `7/120`), `2/61` (`21/610`, $+0.02920$), `5/154` (`3/88 ≈ 0.034091`, $+0.00972$), and **$\phi_{\mathrm{a.a.}} = 17/525$** ($c_{\nu,\mathrm{det}} = +0.00436 > 0$), proving unconditionally **$H > X^{17/500 + \varepsilon} = X^{0.034000 + \varepsilon}$** (**−41.71%** below Grimmelt's $7/120$), tightly bracketed below by $\phi = 1/31$ (`21/620 ≈ 0.033871`) at $-0.00313$ (exact gap $1/7750 \approx 0.000129$).
- **Exact Re-Audit, Oracle & Lean 4 Formalization ([`paper11/lean4/`](paper11/lean4/)):** Backed by `oracle_nodoublecount_check = ALL PASSED`, **`1,259/1,259`** outward-expanded ($10^{10}$) exact Python `fractions.Fraction` box audits across $11$ positive runs, `33/33` direct Bland-rule 3D-LP matches, `11/11` exact 81-state dual $=$ 5D primal equalities, and **16 zero-`sorry` theorems** (zero warnings, standard axioms only) in [`paper11/lean4/GoldbachSubZeroPointZeroThreeFive.lean`](paper11/lean4/GoldbachSubZeroPointZeroThreeFive.lean) (`v4.37.1`, `Init`-only, zero Mathlib).

---

## Certified Follow-Up Addenda (v2 Supplements)

- **Paper 2 v2 Addendum — Unique Optimal Linearly Weighted Möbius Sieve $g_{3/2}$ on $(2/5, 4/9)$ ([`followups/paper2_weighted_mobius_existence/`](followups/paper2_weighted_mobius_existence/)):**
  Proves in closed form (Theorem `thm:fm-g32`, [`addendum.pdf`](followups/paper2_weighted_mobius_existence/addendum.pdf), `4 pp.`, included in Zenodo v2 [10.5281/zenodo.25398430](https://doi.org/10.5281/zenodo.25398430)) that $4\nu > \theta$ truncates $g_\lambda(\mathbf{y}) = (-1)^{|\mathbf{y}|}(1 - \lambda|\mathbf{y}|_1)\mathbf{1}_{|\mathbf{y}|_1 < \theta}$ for $|\mathbf{y}| \ge 4$ and empties $k \ge 8$, forces $\lambda \ge 3/2$ at $(1/5,\dots,1/5)$, and yields exact pointwise non-positivity for every $2 \le k \le 7$ at $\lambda = 3/2$. Using **100% deterministic** interval arithmetic (zero Monte Carlo), $C^-_{\mathrm{det}}(\ge \frac{1}{2}, \theta, 1 - 2\theta)$ reaches **`+0.134210`** at $\theta = 0.4400$ (**38.5×** Paper 2 v1's `0.00348`) and remains certified positive through **$\theta = 0.4435$** ($\nu = 0.1130$, $C^-_{\mathrm{det}} \ge +0.003224 > 0$).
- **Paper 3 v2 Addendum — Exact Two-Channel Bifurcation of Fixed-Modulus Bilinear Type-II Ranges ([`followups/paper3_exact_critical_threshold/`](followups/paper3_exact_critical_threshold/)):**
  Maps the full fixed-$q$ Guth–Maynard vs. Huxley phase diagram ([`addendum.pdf`](followups/paper3_exact_critical_threshold/addendum.pdf), `4 pp.`, included in Zenodo v2 [10.5281/zenodo.25398574](https://doi.org/10.5281/zenodo.25398574)): resolves **Channel 1 ($D_2$ global onset)** at exact rational threshold $\phi_c^{(D_2)} = \frac{7}{92}$ ($\alpha_c = \frac{17}{92}$, pinch $(\frac{12}{17}, \frac{11}{15})$ with $r = \frac{25}{46}$ vs. Huxley excess $+1/184$ at $(\frac{49}{68}, \frac{3}{4})$) and a complete dead zone $[1/16, 7/92)$ with `0` new GM points across 23 slices; and reveals **Channel 2**—four localized non-monotonic $D_1$ re-entrant quantization islands strictly below $\phi = \frac{1}{2m}$ iff $8 \le m \le 11$ (exact rational surplus $\frac{m-7}{10m}$, peaking at $\phi = 1/18$ with margin $+1/45$, tying $1/2$ at $m=7$ and $m=12$, and vanishing at every exact $\phi = 1/(2m)$ slice).
- **Paper 8 v2 Addendum — Fixed-Modulus `HWW-4`/`HWW-5` Depth-5 Buchstab Transfer ([`followups/paper8_hww4_depth5_addendum/`](followups/paper8_hww4_depth5_addendum/)):**
  Extends Paper 8 ([`addendum.pdf`](followups/paper8_hww4_depth5_addendum/addendum.pdf), `6 pp.`, included in Zenodo v2 [10.5281/zenodo.25442569](https://doi.org/10.5281/zenodo.25442569), Concept DOI [`25428393`](https://doi.org/10.5281/zenodo.25428393)) by applying fixed-modulus Harman–Watt–Wong (2004) Theorem 1 Type-$\mathrm{I}_2$ estimates to four- and five-variable residual Depth-4 strata with exhaustive 6-factor subset merges, partial `HWW-5` Depth-6 fallback (zero double counting), and `T4-paired` 4/5-prime recovery across Frontier 9 v1 (`[hi]`) and v2 (`[ultra]`).
  - **Track 1 (100% Unconditional — peer-reviewed theorems only):** Certifies $\phi_{\mathrm{a.a.}} = 4/77$ (`+0.0055` `[hi]`, `+0.0175` `[ultra]`), $\phi_{\mathrm{a.a.}} = 3/58$ (`+0.0115` `[ultra]`), and reaches **$\phi_{\mathrm{a.a.}} = 5/97$** ($c_{\nu,\mathrm{det}} = +0.0070 > 0$), yielding **$H > X^{21/388 + \varepsilon} \approx X^{0.054124}$** under Grimmelt's unconditional $\theta_1 = 21/40$ (and $X^{26/485 + \varepsilon} \approx X^{0.053608}$ under Runbo Li's unrefereed $\theta_1 = 13/25$), with $\phi = 2/39$ at $-0.0003$.
  - **Track 3 (Conditional on unrefereed `arXiv:2507.08296v2` + unconditional HWW 2004):** Certifies $\phi_{\mathrm{a.a.}} = 1/21$ (`+0.0462` `[ultra]`, $H > X^{1/20 + \varepsilon}$), crosses strictly below $1/20$ even under unconditional $\theta_1 = 21/40$ at $\phi_{\mathrm{a.a.}} = 3/64$ (`+0.0165`, $H > X^{63/1280 + \varepsilon} \approx X^{0.049219}$), and reaches **$\phi_{\mathrm{a.a.}} = 2/43$** ($c_{\nu,\mathrm{det}} = +0.0019 > 0$), yielding **$H > X^{21/430 + \varepsilon} \approx X^{0.048837}$** (and $X^{52/1075 + \varepsilon} \approx X^{0.048372}$ under unrefereed $\theta_1 = 13/25$).
  - **Verification:** `628/628` exact Python `fractions.Fraction` boundary-box audits (`244` v1 + `384` v2; `0` failures), `30/30` direct Bland-rule 3D-LP exact matches (`HWW-2` audited `8/8` in v1 across overlapping regimes), and `21` standalone `Init`-only Lean 4 (`v4.37.1`, zero `sorry`) theorems in [`paper8/lean4/`](paper8/lean4/).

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

# Paper 5 (requires g++ with C++17 and python3)
cd ../paper5 && bash reproduce.sh

# Paper 6 (requires g++ with C++17, pthreads, and python3)
cd ../paper6 && bash reproduce.sh

# Paper 7 (requires python3)
cd ../paper7 && bash reproduce.sh

# Paper 8 (requires g++ with C++17 and python3)
cd ../paper8 && bash reproduce.sh

# Paper 9 (requires g++ with C++17 and python3)
cd ../paper9 && bash reproduce.sh

# Paper 10 (requires g++ with C++17 and python3)
cd ../paper10 && bash reproduce.sh

# Paper 11 (requires g++ with C++17, OpenMP, and python3)
cd ../paper11 && bash reproduce.sh

# Paper 2 v2 Weighted Mobius Addendum (requires python3)
cd ../followups/paper2_weighted_mobius_existence && bash reproduce.sh

# Paper 3 v2 Two-Channel Bifurcation Addendum (requires python3)
cd ../followups/paper3_exact_critical_threshold && bash reproduce.sh

# Paper 8 v2 HWW-4/HWW-5 Depth-5 Addendum (requires python3)
cd ../paper8_hww4_depth5_addendum && bash reproduce.sh

# Standalone Init-only Lean 4 (v4.37.1) formalizations (Papers 4, 5, 6, 8, 9, 10, and 11)
(cd paper4/lean4 && lake build && lake env lean VerifyAxioms.lean)
(cd paper5/lean4 && lake build && lake env lean VerifyAxioms.lean)
(cd paper6/lean4 && lake build && lake env lean VerifyAxioms.lean)
(cd paper8/lean4 && lake build && lake env lean VerifyAxioms.lean)
(cd paper9/lean4 && lake build && lake env lean VerifyAxioms.lean)
(cd paper10/lean4 && lake build && lake env lean VerifyAxioms.lean)
(cd paper11/lean4 && lake build && lake env lean VerifyAxioms.lean)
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

@misc{vahedi2026_polytope_9_20,
  author       = {Vahedi, Amir Hossein},
  title        = {Exact Higher-Dimensional Polytopes and Breaking $\theta = 4/9$ to $\theta = 9/20$ in the Anchored Ford--Maynard Prime-Producing Sieve},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25407145},
  url          = {https://doi.org/10.5281/zenodo.25407145}
}

@misc{vahedi2026_half_slope_twists,
  author       = {Vahedi, Amir Hossein},
  title        = {Higher $p$-adic Frobenius Slopes, the Half-Slope Theorem, and Sharp Unit-Root Thresholds for Higher Teichm\"uller Twists on $\mathbb{F}_{p^r}[T^p]$-Cosets},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25407368},
  url          = {https://doi.org/10.5281/zenodo.25407368}
}

@misc{vahedi2026_trilinear_shattering,
  author       = {Vahedi, Amir Hossein},
  title        = {Beyond Fixed-Modulus Bilinear Type-II Limits: Unified $q$-Averaged Guth--Maynard Cusp Cascades and Fixed-Modulus Trilinear Shattering of the $[1/16, 7/92)$ Dead Zone},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25407445},
  url          = {https://doi.org/10.5281/zenodo.25407445}
}

@misc{vahedi2026_short_interval_21_380,
  author       = {Vahedi, Amir Hossein},
  title        = {Breaking Grimmelt's $7/120$ Short-Interval Binary Goldbach Threshold via Fixed-Modulus Harman--Watt--Wong Type-$\mathrm{I}_2$, Zero-$q$-Loss Chen--Gupta--Li Collapse, and Multilinear Buchstab Sieving},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  note         = {v2 includes the HWW-4/HWW-5 Depth-5 Certified Addendum (21/388 unconditional, 21/430 conditional)},
  doi          = {10.5281/zenodo.25442569},
  url          = {https://doi.org/10.5281/zenodo.25442569}
}

@misc{vahedi2026_unconditional_7_170,
  author       = {Vahedi, Amir Hossein},
  title        = {Breaking the $1/20$ Short-Interval Binary Goldbach Barrier Unconditionally via Mixed-Monomial Trilinear Dual-LP Certification, Tripartition Harman--Watt--Wong Sieving, and Guth--Maynard Polylogarithmic Transfer},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25519892},
  url          = {https://doi.org/10.5281/zenodo.25519892}
}

@misc{vahedi2026_unconditional_3_76,
  author       = {Vahedi, Amir Hossein},
  title        = {Breaking the $1/25$ ($0.040$) Short-Interval Binary Goldbach Barrier Unconditionally via Guth--Maynard 2026 Three-State Branching and Prime-Factorization Tree-Disjoint Sieving},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25546739},
  url          = {https://doi.org/10.5281/zenodo.25546739}
}

@misc{vahedi2026_unconditional_17_500,
  author       = {Vahedi, Amir Hossein},
  title        = {Reaching the $17/500$ ($0.034$) Short-Interval Binary Goldbach Threshold Unconditionally via $81$-State Quadrilinear Guth--Maynard Dual-LP Certification},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25608634},
  url          = {https://doi.org/10.5281/zenodo.25608634}
}
```

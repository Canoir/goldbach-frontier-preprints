# Novelty and Prior-Art Audit — Paper 10

**Working Title:** *Breaking the $1/25$ ($0.040$) Short-Interval Binary Goldbach Barrier Unconditionally via Guth--Maynard 2026 Three-State Branching and Prime-Factorization Tree-Disjoint Sieving*  
**Author:** Amir Hossein Vahedi (`Independent Researcher`, ORCID: `0009-0006-4036-7052`)  
**Audit Date:** December 2026

---

## 1. Prior-Art Inventory & Exact Overlap Boundaries

1. **Short-interval binary Goldbach existence (two-factor sieve line):**
   - **Mikawa (1992)** (`7/48`), **Jia (1996b)** (*Acta Arith.* 77, `7/108`), **Harman (2007)** (*Prime-Detecting Sieves*, Ch. 10, `11/180`), and **Grimmelt (2022)** (*Ann. Sc. Norm. Super. Pisa* 23(3), 1395--1416, `7/120 ≈ 0.058333`).
   - **Companion Paper 8 (`10.5281/zenodo.25442569`):** Fixed-modulus Harman--Watt--Wong (2004) Theorem 1 Type-$\mathrm{I}_2$ broke Grimmelt unconditionally to $\phi = 1/19$ (`21/380 ≈ 0.055263`) and `5/97` (`21/388 ≈ 0.054124`).
   - **Companion Paper 9 (`10.5281/zenodo.25519892`, submitted `QJM-D-26-00307`):** Two-state Mixed-Monomial Trilinear Dual-LP (`MM-T3`, 303 triples) broke $1/20 = 0.050$ unconditionally to $\phi = 1/25$ at pure Depth 4 (`21/500 = 0.042000`) and $\phi = 2/51$ with 4/5/6-prime + reversed-Buchstab $V_3$ recovery (`7/170 ≈ 0.041176`), and transferred Guth--Maynard (2026) to *polylogarithmic* moduli $q \le (\log X)^B$ for the localized asymptotic record `17/90`. Reaching below $0.040$ in Paper 9 remained strictly conditional on unrefereed Chen--Gupta--Li (`arXiv:2507.08296v2`).
   - **Distinct novelty of Paper 10:** Paper 10 is **100% unconditional throughout** (zero unrefereed preprint dependencies in any theorem) and resolves the fixed-modulus ($q \le Y^\phi$) Guth--Maynard (2026) inner-scale obstruction identified in Companion Paper 3 (`10.5281/zenodo.25398574`), breaking the $1/25 = 0.040$ barrier unconditionally.

2. **Fixed-modulus Guth--Maynard (*Annals of Mathematics*, Vol. 203, No. 2, 2026, Thm. 1.1):**
   - **Prior barrier:** Paper 3 proved that fixed-modulus character-summed Guth--Maynard yields zero enlargement of the bilinear Type-II band $\alpha_{\mathrm{low}}(\phi)$. Pure-power multilinear envelopes (`env_mode = 11`) gain only `+0.0005` net sieve density because `GM26_q` beats `min(HLS, Huxley)` only on `0.70 < s < 0.80` and `l < (10/11)(T - phi)`.
   - **Novelty here:** Three-State Mixed-Monomial Trilinear Dual-LP Certification (`MM-T3-GM26`, $3^3 = 27$ states) isolates the deep off-diagonal state $r > e_j\cdot z + \phi$ where the $q N^2 V^{-2}$ term collapses out cleanly, beating the Montgomery--Huxley cusp across $0 < L_{\min,j} < \frac{10}{11}(T - \phi)$ with peak saving $\frac{1}{12}(T - \phi)$ at $L_{\min,j} = \frac{5}{6}(T - \phi)$, plus an explicit rational primal witness (`183/26000 > 0`) proving State 1 is mandatory for soundness.

3. **Buchstab prime-multiplicity decomposition & tree-disjoint recovery:**
   - **Prior sieve recovery:** Paper 9 took $\max(\mathrm{rev}_3, r_4 + r_5 + r_6)$ on residual Depth-2 boxes, discarding $\Omega(n) = 3$ weight ($m = p_3$ prime) completely.
   - **Novelty here:** Exact disjoint separation of $\Omega(n) = 3$ ($4 \times 4$ sub-cell three-prime recovery across all $3$ prime-slot placements) from $\Omega(n) \ge 4$ (per-slice $q_1 = P^-(m)$ prime-factorization tree), paired with $S(6,3)=90$ Depth-4 residual recovery (`U2`), adaptive inner discretization (`U3`), and an all-true no-double-counting numerical oracle (`oracle_nodoublecount_check`).

---

## 2. Strict Epistemic Classification

| Claim | Status | Exact Dependencies |
| :--- | :--- | :--- |
| `MM-T3-GM26` 3-state Dual-LP + cusp dominance | **100% Unconditional** | Montgomery (1971), Huxley (1975), Guth--Maynard (2026, *Ann. of Math.*), Khale (2024) |
| Buchstab $\Omega(n) = 3 \sqcup \Omega(n) \ge 4$ tree-disjoint recovery (`U1`+`U2`) | **100% Unconditional** | Classical Buchstab identity (Friedlander--Iwaniec, Harman) |
| Main Theorem: $H > X^{3/76 + \varepsilon} \approx X^{0.039474}$ ($\phi = 5/133$; pure-D4 $H > X^{21/520 + \varepsilon}$ at $\phi = 1/26$) | **100% Unconditional** | Peer-reviewed results only ($\theta_1 = 21/40$, zero preprints) |
| Secondary $\theta_1 = 13/25$ table footnote ($26/665 \approx 0.039098$, pure-D4 $1/25 = 0.040000$) | **Unrefereed (excluded from theorems)** | Runbo Li `arXiv:2308.04458`, `arXiv:2610.18923` via Paper 3 Thm. 1.5 |
| Lean 4 formalization (`lean4_paper10/`, `11` theorems) | **Kernel-checked (`Init`-only)** | Lean 4 `v4.37.1`, zero Mathlib, zero `sorry`, standard axioms only |

# Novelty and Prior-Art Audit — Paper 8

**Working Title:** *Breaking Grimmelt's $7/120$ Short-Interval Binary Goldbach Threshold via Fixed-Modulus Harman--Watt--Wong Type-$\mathrm{I}_2$, Zero-$q$-Loss Chen--Gupta--Li Collapse, and Multilinear Buchstab Sieving*  
**Author:** Amir Hossein Vahedi (`Independent Researcher`, ORCID: `0009-0006-4036-7052`)  
**Audit Date:** December 2026

---

## 1. Prior-Art Inventory & Exact Overlap Boundaries

1. **Short-interval binary Goldbach existence (two-factor sieve line):**
   - **Mikawa (1992)** (`7/48`), **Jia (1996b)** (*Acta Arith.* 77, `7/108`), **Harman (2007)** (*Prime-Detecting Sieves*, Ch. 10, `11/180`), and **Grimmelt (2022)** (*Ann. Sc. Norm. Super. Pisa* 23(3), 1395--1416, `arXiv:1910.05187`, `7/120 = (21/40) * (1/9)`).
   - **Novelty here:** Grimmelt (2022) improved the *outer* exponent $\theta_1$ from $11/20$ to $21/40$ (via Baker--Harman--Pintz 2001) while keeping Jia--Harman's *inner* exponent fixed at $\phi_{\mathrm{a.a.}} = 1/18$. No published paper lowers $\phi_{\mathrm{a.a.}}$ strictly below $1/18$ in short-interval binary Goldbach. Our **Track 1** lowers $\phi_{\mathrm{a.a.}}$ unconditionally to $1/19$ ($H > X^{21/380+\varepsilon} \approx X^{0.055263} < X^{7/120}$).

2. **Asymptotic short-interval Goldbach & large-value theorems:**
   - **Perelli & Pintz (1993)** (`1/3`, `7/36`), **Huxley (1972, 1975)**, **Montgomery (1971)**, **Gallagher (1970)**, **Guth & Maynard (2026)** (*Ann. of Math.* 203(2), 623--675), and **Chen, Gupta & Li (2025)** (`arXiv:2507.08296v2`, unrefereed).
   - **Companion Papers 3 & 7:** Paper 3 (`10.5281/zenodo.25398574`) proved the fixed-$q$ bilinear Type-II obstruction (`16/135` at $\phi = 1/18$) and polylogarithmic-$q$ transfer lemma; Paper 7 proved exact `Fraction` fixed-$q$ Type-III trilinear wins against Huxley.
   - **Novelty here:** Zero-$q$-loss collapse of Chen--Gupta--Li Theorem 1.1 across $\nu \in [2/3, 1)$ ($\phi \le 4/9$), exact endpoint shift `16/135 -> 31/252` (pinch `-17/1080`), **Track 2** zero-HWW certification down to $\phi = 5/94$, and **Track 3** combined certification down to $\phi = 3/62$ ($H > X^{63/1240+\varepsilon}$).

3. **Watt / Harman--Watt--Wong mean-value theorems & $q=1$ short-interval primes:**
   - **Watt (1995)** (*J. Number Theory* 53, 179--210), **Jia (1996a)** (*Acta Arith.* 76, `1/20` for $q=1$ primes), **Kim & Sarnak (2003)** (*J. Amer. Math. Soc.* 16, `7/64`), **Harman, Watt & Wong (2004)** (*Quart. J. Math.* 55(3), 307--324, Theorem 1, `Zbl 1070.11036`), **Khale (2024)** (*Quart. J. Math.* 75(1), 299--332), **Runbo Li (`2308.04458`, `2407.05651`, `2610.18923`, unrefereed)**.
   - **Novelty here:** Explicit fixed-$q$ Perron--Plancherel transfer of HWW (2004) Theorem 1 at $q \le Y^\phi$ with only the Kim--Sarnak $7/64$ $q$-loss, paired with the Parseval-monotonicity character-twisted fundamental lemma and the three-regime small-prime Type-II lemma (zero $\phi$-headroom loss), integrated into a deterministic outward-safe multilinear Buchstab sieve with exact `Fraction` re-audits (`384/384`) and an `Init`-only Lean 4 formalization (`17` theorems, `0` `sorry`).

---

## 2. Strict Epistemic Classification

| Claim | Status | Dependencies |
| :--- | :--- | :--- |
| Track 1: $H > X^{21/380+\varepsilon}$ ($\phi_{\mathrm{a.a.}} = 1/19$) | **100% Unconditional** | Huxley, Montgomery, Kim--Sarnak, HWW 2004 Thm. 1, Khale 2024, Grimmelt 2022 |
| Track 2: $H > X^{21/376+\varepsilon}$ ($\phi_{\mathrm{a.a.}} = 5/94$, zero HWW) | **Conditional (1 preprint)** | Unrefereed Chen--Gupta--Li `arXiv:2507.08296` Thm. 1.1 |
| Track 3: $H > X^{21/400+\varepsilon}$ (D4 at $1/20$) and $H > X^{63/1240+\varepsilon}$ ($3/62$) | **Conditional (1 preprint)** | Unrefereed `arXiv:2507.08296` + unconditional HWW 2004 Thm. 1 |
| Outer exponent $\theta_1 = 13/25$ variants (`26/475`, `13/235`, `13/250`, `39/775`) | **Conditional (additional)** | Unrefereed Runbo Li `arXiv:2308.04458`, `arXiv:2610.18923` via Paper 3 Thm. 1.5 |
| Lean 4 formalization (`17` theorems) | **Kernel-checked (`Init`-only)** | Lean 4 `v4.37.1`, zero Mathlib, zero `sorry`, standard axioms only |

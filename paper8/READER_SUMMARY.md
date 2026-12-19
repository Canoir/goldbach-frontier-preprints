# Reader Summary — Paper 8

**Title:** *Breaking Grimmelt's $7/120$ Short-Interval Binary Goldbach Threshold via Fixed-Modulus Harman--Watt--Wong Type-$\mathrm{I}_2$, Zero-$q$-Loss Chen--Gupta--Li Collapse, and Multilinear Buchstab Sieving*  
**Author:** Amir Hossein Vahedi (Independent Researcher)  
**ORCID:** [0009-0006-4036-7052](https://orcid.org/0009-0006-4036-7052)

---

## 1. Main Question

Can we prove that **almost all even numbers** in a shorter interval $(X - H, X]$ are sums of two primes ($2n = p + q$), beating Lasse Grimmelt's peer-reviewed world record $H > X^{7/120 + \varepsilon} \approx X^{0.058333}$ (2022)?

In Grimmelt's two-factor framework ($H = X^{\theta_1 \cdot 2\phi_{\mathrm{a.a.}}}$), the outer factor $\theta_1 = 21/40$ comes from Baker--Harman--Pintz, and the inner factor has been stuck at $\phi_{\mathrm{a.a.}} = 1/18$ since Jia (1996). Paper 8 lowers $\phi_{\mathrm{a.a.}}$ strictly below $1/18$ in **three clearly separated tracks**:

1. **Track 1 — 100% Unconditional (Peer-Reviewed Inputs Only):**
   - Lowers $\phi_{\mathrm{a.a.}}$ from $1/18$ to **$1/19$** (high-resolution deterministic certification: `c_det_4p = +0.0203 > 0`), and down to $5/94$ on the standard grid (`+0.0146`).
   - With Grimmelt's unconditional $\theta_1 = 21/40$, this gives **$H > X^{21/380 + \varepsilon} \approx X^{0.055263}$**, strictly beating $7/120 \approx 0.058333$ with **zero unrefereed preprints**.
   - Key insight: combining the peer-reviewed fixed-modulus Harman--Watt--Wong (2004) mean-value theorem with multilinear Type-III/IV/V Buchstab sieving produces a strict synergy—neither ingredient crosses zero on its own (`P345-Hux` alone: `-0.2160`; `Bilin-Hux+HWW` alone: `-0.1763`; combined at `1/18`: `+0.0954`).

2. **Track 2 — Conditional on Chen--Gupta--Li (`arXiv:2507.08296`) Only, Zero HWW:**
   - Proves a zero-$q$-loss collapse of Chen--Gupta--Li Theorem 1.1 for $\phi \le 4/9$ and $\nu \in [2/3, 1)$, lifting the bilinear lower endpoint at $\phi = 1/18$ from $16/135$ to $31/252$.
   - Certifies down to **$\phi_{\mathrm{a.a.}} = 5/94$** (`+0.0179`), giving $H > X^{21/376 + \varepsilon} \approx X^{0.055851}$ (or $X^{13/235 + \varepsilon} \approx X^{0.055319}$ with Runbo Li's unrefereed $\theta_1 = 13/25$) **without any HWW / Kloosterman-sum input**.

3. **Track 3 — Conditional Combined (Chen--Gupta--Li + HWW 2004):**
   - Certifies pure Depth-4 positivity at **$\phi_{\mathrm{a.a.}} = 1/20$** (`d4 = +0.0226`, `456p = +0.0900`, $H > X^{21/400 + \varepsilon} = X^{0.0525}$, or $X^{13/250 + \varepsilon} = X^{0.0520}$ with $\theta_1 = 13/25$).
   - Certifies down to **$\phi_{\mathrm{a.a.}} = 3/62$** (`+0.0266`), giving **$H > X^{63/1240 + \varepsilon} \approx X^{0.050806}$** (or $X^{39/775 + \varepsilon} \approx X^{0.050323}$ with $\theta_1 = 13/25$).

---

## 2. How Every Number Is Checked

- **Zero Monte Carlo / zero midpoint heuristics:** A deterministic C++17/Python 3 kernel performs outward-safe box certification with explicit safety margins.
- **Exact rational re-audit:** **384/384** tightest outward-expanded boundary boxes (`348` HWW + `36` baseline, including `30/30` direct Bland-rule 3D simplex LP matches and exact `HWW-2`/`HWW-3` slack checks) were independently re-audited in exact Python `fractions.Fraction`.
- **Lean 4 formalization:** `lean4_paper8/GoldbachShortIntervals.lean` checks **17 exact algebraic and rational theorems** in standalone `Init`-only Lean 4 (`v4.37.1`), with zero Mathlib, zero `sorry`, and standard Lean axioms only.

---

## 3. Epistemic Honesty Note

Only **Track 1** ($H > X^{21/380+\varepsilon}$) is 100% unconditional. **Track 2** and **Track 3** rely on the unrefereed preprint Chen--Gupta--Li (`arXiv:2507.08296`), and any exponent citing $\theta_1 = 13/25$ additionally relies on Runbo Li's unrefereed preprints (`arXiv:2308.04458`, `arXiv:2610.18923`).

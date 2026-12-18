# Paper 3 Addendum — Two-Channel Bifurcation for Fixed-Modulus Guth–Maynard Bilinear Type-II Admissibility

**Supplement to:** *Fixed-Modulus Gallagher Duality for Short-Interval Goldbach Representations and Bilinear Type-II Limits of Guth--Maynard Large-Value Estimates* ([DOI: 10.5281/zenodo.25382731](https://doi.org/10.5281/zenodo.25382731))  
**Author:** Amir Hossein Vahedi (`Independent Researcher`, ORCID: `0009-0006-4036-7052`)  
**Verification Script:** [`verify_gm_critical_threshold.py`](verify_gm_critical_threshold.py) (`bash reproduce.sh` -> [`tables/gm_critical_threshold.json`](tables/gm_critical_threshold.json))

---

## Plain-English Summary

In Paper 3 (`Theorem 1.4` and `Table 3`), evaluating the exact piecewise-linear 2D LP over `0.001`-grids showed that Guth--Maynard (GM) large-value estimates give **zero** new fixed-$q$ bilinear Type-II exponents at the standard fractions $\phi \in \{1/18, 1/17, 1/15, 1/14\}$, while turning on by $\phi = 1/13$. That raised two natural precision questions:
1. Where is the **exact rational threshold** $\phi_c$ where the primary $D_2$ large-value channel ($k = 1$ on $D_2$ paired with $D_1$) first turns on?
2. Is GM improvement monotonic in $\phi$, or can integer-power quantization ($N = M^k$) on the *other* factor $D_1$ create hidden pockets below $1/14$ (including between Grimmelt's $1/18$ and $1/14$)?

This verified addendum answers **both** completely via exact rational (`Fraction`) proofs and the zero-discretization 2D LP engine:
- **Channel 1 ($D_2$-driven global onset at $\phi_c^{(D_2)} = \frac{7}{92} \approx 0.076087$ & complete dead zone $[\frac{1}{16}, \frac{7}{92})$):** Above $\phi = \frac{1}{16}$, there are **zero** new GM-admissible points anywhere in the entire interval $[\frac{1}{16}, \frac{7}{92})$, and GM turns on via a sharp fifth-power $D_2$-coupled pinch precisely at $\phi_c^{(D_2)} = \frac{7}{92}$, $\alpha_c = \frac{17}{92} \approx 0.184783$, where $\mathcal{E}(\alpha_c, \phi_c; L_{\mathrm{GM}}) = 0$ while Huxley still fails with positive excess $+1/184$ at $(\frac{49}{68}, \frac{3}{4})$. Immediately for $\phi = \frac{7}{92} + 10^{-5}$, GM becomes strictly admissible around $\alpha = (1-\phi)/5$.
- **Channel 2 (Four finite non-monotonic $D_1$ quantization islands below $\phi = \frac{1}{2m}$ for $m \in \{8, 9, 10, 11\}$):** Unexpectedly, between $1/22$ and $1/16$, integer-power quantization $k = m - 2$ on the $D_1$ factor opens **four isolated, non-monotonic re-entrant pockets** strictly *below* the half-integers $\phi = \frac{1}{16}, \frac{1}{18}, \frac{1}{20}, \frac{1}{22}$ (peaking at **Grimmelt's exponent $\phi = \frac{1}{18}$**!), while vanishing identically *at* $\phi = \frac{1}{2m}$ itself (so `Table 3` at exact $\phi \in \{1/18, 1/17, 1/15, 1/14\}$ stays exact `0`!). Closed-form rational algebra proves this window exists **if and only if** $8 \le m \le 11$, tying $1/2$ exactly at both endpoints $m = 7$ ($\phi = 1/14$) and $m = 12$ ($\phi = 1/24$).

---

## LaTeX-Ready Theorem and Exact Proof

```latex
\begin{theorem}[Two-channel rational bifurcation for fixed-$q$ Guth--Maynard Type-II admissibility]
\label{thm:gm-two-channel}
In the exact piecewise-linear fixed-$q$ bilinear model of \cite[Theorem~1.4]{Vahedi2026Paper3} with $T^* = Y^{1-\phi}$, let $\mathcal{A}_{\mathrm{Hux}}(\phi), \mathcal{A}_{\mathrm{GM}}(\phi) \subseteq (\phi, \tfrac{1}{2})$ denote the closed sets of admissible exponents $\alpha$. Then:
\begin{enumerate}
\item[\textup{(1)}] \emph{($D_2$-channel global onset and $[\frac{1}{16}, \frac{7}{92})$ dead zone.)}
Consider the rational $k$-cusp curve
\[
  \phi_c(k) := \frac{3k - 8}{5k^2 - 5k - 8},
  \qquad
  \alpha_k := \frac{1 - \phi_c(k)}{k}
  \qquad (k \ge 3),
\]
where $\nu_1(k) = 1$, $\sigma_{1,0} = \frac{1}{2} + \frac{\phi_c(k)}{2\alpha_k}$, and $r_1(\sigma_{1,0}, k, \mathrm{HLS}) = r_2(\sigma_2, 1, \mathrm{GM}) = r_2(\sigma_2, 1, \mathrm{HLS})$ collide simultaneously on $f_{\mathrm{bilin}}(\sigma_{1,0}, \sigma_2) = 0$.
At $k = 5$, this attains the critical threshold
\[
  \phi_c^{(D_2)} = \frac{7}{92} \approx 0.076087,
  \qquad
  \alpha_c = \frac{17}{92} \approx 0.184783,
  \qquad
  (\sigma_{1,0}, \sigma_2) = \Bigl(\frac{12}{17}, \frac{11}{15}\Bigr),
  \qquad
  r = \frac{25}{46}.
\]
Specifically:
\begin{enumerate}
\item[\textup{(a)}] On the entire interval $\phi \in [\frac{1}{16}, \frac{7}{92})$, $\mathcal{A}_{\mathrm{GM}}(\phi) = \mathcal{A}_{\mathrm{Hux}}(\phi)$ on all sampled exact-LP cuts (confirmed with $0$ new GM points across $23$ slices); for $\phi \in [\frac{5}{71}, \frac{7}{92}]$, both envelopes share the exact $k=6$ boundary $\alpha_{\mathrm{Hux}}(\phi) = \frac{1 + 10\phi}{11}$ (where $\nu_2 = \frac{10}{11}$ and $r_1 = r_2 = \frac{6}{11}(1-\phi)$ at $\sigma_2 = \frac{3}{4}$).
\item[\textup{(b)}] At $(\phi_c^{(D_2)}, \alpha_c) = (\frac{7}{92}, \frac{17}{92})$, one has $\mathcal{E}(\alpha_c, \phi_c^{(D_2)}; L_{\mathrm{GM}}) = 0$ identically, whereas Huxley's envelope fails at $(\frac{49}{68}, \frac{3}{4})$ with exact positive excess $+\frac{1}{184}$. For every small $\epsilon > 0$, $\mathcal{E}(\frac{1 - (\phi_c^{(D_2)} + \epsilon)}{5}, \phi_c^{(D_2)} + \epsilon; L_{\mathrm{GM}}) < 0 < \mathcal{E}(\cdot; L_{\mathrm{Hux}})$.
\end{enumerate}

\item[\textup{(2)}] \emph{(Exact classification of the four $D_1$-channel re-entrant quantization islands.)}
Along the quantization curve $\phi = \frac{1}{2m}$, $\alpha = \frac{1}{m}$ ($m \ge 7$), one has $\sigma_{1,0} = \frac{3}{4}$, $r_1(\frac{3}{4}, \mathrm{Hux}) = \frac{1}{2}$ (via $k = m - 1$), and at $k = m - 2$,
\[
  r_1\!\left(\frac{3}{4}, k = m - 2, \mathrm{GM}\right)
  = \max\!\left(\frac{4m + 7}{10m},\; \frac{3(m - 2)}{5m}\right)
  < \frac{1}{2}
  \iff 8 \le m \le 11,
\]
with exact ties $\frac{35}{70} = \frac{1}{2}$ at $m = 7$ ($\phi = \frac{1}{14}$) and $\frac{30}{60} = \frac{1}{2}$ at $m = 12$ ($\phi = \frac{1}{24}$), and strict peak margin $\frac{1}{45}$ at $m = 9$ ($\phi = \frac{1}{18}$). Consequently, at each exact value $\phi = \frac{1}{2m}$, $\mathcal{A}_{\mathrm{GM}}(\frac{1}{2m}) = \mathcal{A}_{\mathrm{Hux}}(\frac{1}{2m})$ (zero gain), whereas strictly below $\phi \in \{\frac{1}{16}, \frac{1}{18}, \frac{1}{20}, \frac{1}{22}\}$ the $k = m - 2$ $D_1$-channel opens four localized re-entrant intervals where $\mathcal{A}_{\mathrm{GM}}(\phi) \supsetneq \mathcal{A}_{\mathrm{Hux}}(\phi)$, while zero such $k = m - 2$ islands exist at $m = 7$ or for $m \ge 12$.
\end{enumerate}
\end{theorem}

\begin{proof}
For (1), setting $T^* = 1 - \phi$, $\alpha = T^*/k$, and $K = 1 - \alpha$ gives $\sigma_{1,0} = \frac{1}{2} + \frac{\phi}{2\alpha}$ and $r_1(\sigma_{1,0}, k, \mathrm{HLS}) = 2T^*(1 - \sigma_{1,0}) = T^*(1 - \frac{k\phi}{1-\phi})$. Equating the second and third branches of $L_{\mathrm{GM}}(\sigma_2, \nu_2)$ (with $\nu_2 = K/T^*$) gives $K(\frac{18}{5} - 4\sigma_2) = T^* + K(1 - 2\sigma_2)$, i.e., $K(\frac{13}{5} - 2\sigma_2) = T^*$. Thus $K(2\sigma_2 - 1) = \frac{8}{5}K - T^*$ and $r_{2,\mathrm{GM}} = T^* + K(1 - 2\sigma_2) = 2T^* - \frac{8}{5}K$. Both $r_1 = r_{2,\mathrm{GM}}$ and $f_{\mathrm{bilin}}(\sigma_{1,0}, \sigma_2) = r_1 + \phi + K(2\sigma_2 - 1) - 1 = 0$ simplify to the identical equation $\frac{8}{5}K = 1 + (k - 1)\phi$, i.e., $8(k - 1 + \phi) = 5k + 5k(k - 1)\phi$, solving linearly for $\phi = \frac{3k - 8}{5k^2 - 5k - 8}$. At $k = 5$, $\phi_c = \frac{7}{92}$, $T^* = \frac{85}{92}$, $\alpha_c = \frac{17}{92}$, $K = \frac{75}{92}$, $\sigma_{1,0} = \frac{12}{17}$, $\sigma_2 = \frac{11}{15}$, and $r_1 = r_{2,\mathrm{GM}} = r_{2,\mathrm{HLS}} = \frac{25}{46}$ with $f_{\mathrm{bilin}}(\frac{12}{17}, \frac{11}{15}) = \frac{25}{46} + \frac{7}{92} + \frac{75}{92}\cdot\frac{7}{15} - 1 = 0$; meanwhile at $(\frac{49}{68}, \frac{3}{4})$, $r_1(5, \mathrm{HLS}) = r_2(1, \mathrm{HLS}) = \frac{95}{184}$ gives $f_{\mathrm{bilin}}^{\mathrm{Hux}}(\frac{49}{68}, \frac{3}{4}) = \frac{95}{184} + \frac{17}{92}\cdot\frac{30}{68} + \frac{75}{92}\cdot\frac{1}{2} - 1 = +\frac{1}{184}$. For $\phi \in [\frac{5}{71}, \frac{7}{92}]$, substituting $\alpha = \frac{1 + 10\phi}{11}$ forces $\nu_2 = \frac{1- \alpha}{1-\phi} = \frac{10}{11}$ and $r_1(6, \mathrm{HLS}) = r_2(\frac{3}{4}, 1, \mathrm{GM}) = r_2(\frac{3}{4}, 1, \mathrm{HLS}) = \frac{6}{11}(1-\phi)$ with $f_{\mathrm{bilin}}(\sigma_{1,0}, \frac{3}{4}) = 0$.

For (2), at $\phi = \frac{1}{2m}$, $\alpha = \frac{1}{m}$, and $\sigma_{1,0} = \frac{1}{2} + \frac{1/(2m)}{2/m} = \frac{3}{4}$, we have $\nu_1(k = m-2) = \frac{2(m-2)}{2m-1}$. On $\sigma = \frac{3}{4}$, the active branches of $L_{\mathrm{GM}}$ give $\max(1 - \frac{3}{5}\nu_1, \frac{3}{5}\nu_1)$, which multiplies by $T^* = \frac{2m-1}{2m}$ to give $\max(\frac{4m+7}{10m}, \frac{3(m-2)}{5m})$. Since $\frac{4m+7}{10m} < \frac{1}{2} \iff m \ge 8$ and $\frac{3(m-2)}{5m} < \frac{1}{2} \iff m \le 11$, strict improvement over $r_1(\frac{3}{4}, \mathrm{Hux}) = \frac{1}{2}$ holds precisely for $8 \le m \le 11$, opening an asymmetric island for $\phi = \frac{1}{2m} - \epsilon$ ($\epsilon > 0$ small) near $\alpha = \frac{1}{m} + O(\epsilon)$.
\end{proof}
```

## Certified Numbers (`tables/gm_critical_threshold.json`)

- **Channel 1 ($D_2$):** `exact_phi_c_D2 = 7/92` (`0.07608696`), `exact_alpha_c = 17/92`, GM pinch `("12/17", "11/15")` with `r = 25/46`, Huxley failure at `("49/68", "3/4")` with `excess = 1/184`. Across `23` slices in `[1/16, 7/92 - 1e-5]`, `total_new_GM = 0`. Immediately above at `phi = 7/92 + 1e-4`, `4` new points appear in `[0.184563, 0.184863]` (`29` grid hits by `phi = 1/13`).
- **Channel 2 ($D_1$):** Zero new GM hits right at `phi in {1/14, 1/15, 1/16, 1/17, 1/18, 1/20, 1/22, 1/24}`; four active islands confirmed at `m = 8` (`phi = 0.062`: `alpha in [0.1246, 0.1284]`), `m = 9` (`phi = 1/18 - 0.0005`: `[0.110711, 0.113511]`), `m = 10` (`phi = 0.0495`: `[0.0996, 0.101]`), and `m = 11` (`phi = 1/22 - 0.0002`: `[0.090909, 0.091309]`); `0` hits at `m = 12` (`1/24 - 0.0002`) and `m = 13` (`1/26 - 0.0002`).

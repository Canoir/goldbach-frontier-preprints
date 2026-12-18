# Paper 2 Addendum — Unique Optimal Linearly Weighted Möbius Sieve $g_{3/2}$ on $(\frac{2}{5}, \frac{4}{9})$

**Supplement to:** *Polytope-Geometry Verification and Refined Deterministic Bounds for Anchored Ford--Maynard Sieve Inequalities* ([DOI: 10.5281/zenodo.25382729](https://doi.org/10.5281/zenodo.25382729))  
**Author:** Amir Hossein Vahedi (`Independent Researcher`, ORCID: `0009-0006-4036-7052`)  
**Verification Script:** [`verify_fm_weighted_mobius.py`](verify_fm_weighted_mobius.py) (`bash reproduce.sh` -> [`tables/fm_weighted_mobius.json`](tables/fm_weighted_mobius.json), elapsed `26.89s`)

---

## Plain-English Summary

In Paper 2 (`Section 1`, `Tables 1--2`), replacing the combinatorial upper-bound envelope by a pure-simplex non-binary Möbius sieve ($g(\mathbf{y})$ depending linearly on $|\mathbf{y}|_1$ rather than only $|\mathbf{y}|$) was highlighted as the primary analytic lever to push certified positivity of the anchored-at-$\frac{1}{2}$ Ford--Maynard existence functional $C^-(\gamma, \theta, 1 - 2\theta)$ substantially beyond Paper 2's $(\theta, \nu) = (0.440, 0.120)$ barrier (`0.00348` certified, `0.01775` refined).

This addendum proves a **closed-form, zero-computer algebraic admissibility theorem** for the one-parameter linearly weighted Möbius sieve
\[
  g_\lambda(\varnothing) = 1, \qquad
  g_\lambda(x) = -\mathbf{1}_{x < \theta}, \qquad
  g_\lambda(\mathbf{y}) = (-1)^{|\mathbf{y}|}\bigl(1 - \lambda |\mathbf{y}|_1\bigr)\mathbf{1}_{|\mathbf{y}|_1 < \theta} \quad (|\mathbf{y}| \ge 2)
\]
uniformly across the entire open interval $\theta \in (\frac{2}{5}, \frac{4}{9})$ ($\nu = 1 - 2\theta \in (\frac{1}{9}, \frac{1}{5})$):
- **Unique sharp slope $\lambda = \frac{3}{2}$:** Evaluating at the symmetric 5-tuple $(\frac{1}{5}, \frac{1}{5}, \frac{1}{5}, \frac{1}{5}, \frac{1}{5})$ forces $\lambda \ge \frac{3}{2}$, and precisely at $\lambda = \frac{3}{2}$ every $k \in \{2, \dots, 7\}$ collapses to an exact closed form bounded $\le 0$, while $k \ge 8$ is identically empty since $4\nu > \theta$.
- **Automatic truncation & 38.5x bound boost:** Because $4\nu > \theta$, $g_{3/2}(\mathbf{y}) = 0$ for all $|\mathbf{y}| \ge 4$. Using 100% deterministic interval enclosures (**zero Monte Carlo randomness**), uniformly for all $\gamma \ge \frac{1}{2}$:
  - At $\theta = 0.4400$ ($\nu = 0.1200$, half-width $0.0600$): $C^-_{\mathrm{det}} \ge +0.134210$ (**38.5x** Paper 2's `0.00348` certified bound and **7.6x** Paper 2's `0.01775` refined bound).
  - Positivity remains deterministically certified all the way to $\theta = 0.4435$ ($\nu = 0.1130$, half-width $0.0565$): $C^-_{\mathrm{det}} \ge +0.003224 > 0$.

---

## LaTeX-Ready Theorem and Exact Algebraic Proof

```latex
\begin{theorem}[Algebraic admissibility and sharp optimality of $g_{3/2}$ on $(2/5, 4/9)$]
\label{thm:fm-g32}
Let $\theta \in (\frac{2}{5}, \frac{4}{9})$ and $\nu := 1 - 2\theta \in (\frac{1}{9}, \frac{1}{5})$, so that $4\nu = 4 - 8\theta > \theta$ and $1 - \theta > \frac{1}{2}$. For $\lambda \in \mathbb{R}$, define the symmetric linear-sum M\"obius weight on unordered tuples $\mathbf{y} = (y_1, \dots, y_r)$ by
\[
  g_\lambda(\varnothing) := 1,
  \qquad
  g_\lambda(x) := -\mathbf{1}_{x < \theta},
  \qquad
  g_\lambda(\mathbf{y}) := (-1)^{|\mathbf{y}|}\bigl(1 - \lambda |\mathbf{y}|_1\bigr)\mathbf{1}_{|\mathbf{y}|_1 < \theta}
  \quad (|\mathbf{y}| \ge 2),
\]
where $|\mathbf{y}|_1 := \sum_{j=1}^r y_j$. For any ordered $k$-tuple $\mathbf{x} = (x_1, \dots, x_k) \in H_{\mathrm{sup}}(\theta) \cap \mathbb{R}^k$ (i.e., $\nu \le x_1 \le \dots \le x_k$, $\sum_{j=1}^k x_j = 1$, and no subset $S \subseteq [k]$ satisfies $\sum_{j \in S} x_j \in [\theta, 1-\theta]$):
\begin{enumerate}
  \item[\textup{(1)}] \emph{(Automatic truncation and emptiness for $k \ge 8$.)} Every $r$-tuple $\mathbf{y}$ with $r \ge 4$ satisfies $|\mathbf{y}|_1 \ge 4\nu > \theta$, so $g_\lambda(\mathbf{y}) = 0$ whenever $|\mathbf{y}| \ge 4$. Furthermore, for every $k \ge 8$,
  \[
    x_1 + x_2 + x_3 + x_4 \in \bigl[4\nu,\; \tfrac{4}{k}\bigr] \subseteq \bigl(\theta,\; \tfrac{1}{2}\bigr] \subset (\theta, 1 - \theta),
  \]
  so $H_{\mathrm{sup}}(\theta) \cap \mathbb{R}^k = \varnothing$ identically for all $k \ge 8$.

  \item[\textup{(2)}] \emph{(Unique sharpness $\lambda = \frac{3}{2}$ and exact pointwise non-positivity for $2 \le k \le 7$.)} Any $\lambda$ for which $(\mathbf{1} \star g_\lambda)(\mathbf{x}) \le 0$ at $\mathbf{x} = (\frac{1}{5}, \frac{1}{5}, \frac{1}{5}, \frac{1}{5}, \frac{1}{5}) \in H_{\mathrm{sup}}(\theta)$ must satisfy $\lambda \ge \frac{3}{2}$. At $\lambda = \frac{3}{2}$, $g_{3/2}$ is algebraically admissible across all $\theta \in (\frac{2}{5}, \frac{4}{9})$:
  \begin{enumerate}
    \item[\textup{($k = 2$)}] $x_1 < \theta < 1 - \theta < x_2$, so $m = 1$ and $(\mathbf{1} \star g_{3/2})(\mathbf{x}) = 1 - 1 = 0$.
    \item[\textup{($k = 3$)}] Either $x_3 < \theta$ ($m = 3$, no pair sum $< \theta$ since $x_1 + x_2 = 1 - x_3 > 1 - \theta > \theta$), giving $(\mathbf{1} \star g_{3/2}) = -2$; or $x_3 > 1 - \theta$ ($m = 2$, $S := x_1 + x_2 = 1 - x_3 < \theta$), giving $(\mathbf{1} \star g_{3/2}) = 1 - 2 + (1 - \frac{3}{2}S) = -\frac{3}{2}S < 0$.
    \item[\textup{($k = 4$)}] Either $x_4 > 1 - \theta$ ($m = 3$, $S := 1 - x_4 < \theta$, so all $3$ pairs and the unique triple have sum $\le S < \theta$), giving
    \[
      (\mathbf{1} \star g_{3/2}) = 1 - 3 + (3 - 3S) - \bigl(1 - \tfrac{3}{2}S\bigr) = -\tfrac{3}{2}S < 0;
    \]
    or $m = 4$ (every triple sum $\ge 1 - x_4 > 1 - \theta > \theta$, so $0$ triples $< \theta$; partitioning the $6$ pairs into $3$ complementary couples $\{E, E^c\}$ of sum $1$ leaves at most one pair $< \theta$ per couple, hence $p \le 3$ pairs $< \theta$), giving
    \[
      (\mathbf{1} \star g_{3/2}) = 1 - 4 + \sum_{\substack{E \in \binom{[4]}{2} \\ s(E) < \theta}} \bigl(1 - \tfrac{3}{2}s(E)\bigr) \le -3 + 3(1 - 3\nu) = -9\nu < 0.
    \]
    \item[\textup{($k = 5$)}] Since $4\nu > \theta$, $x_5 = 1 - (x_1+\dots+x_4) < 1 - \theta$, forcing $m = 5$ and $s(E) \notin [\theta, 1-\theta]$ for all subsets $E$. Because $s(E) + s(E^c) = 1$, bijection $E \leftrightarrow E^c$ between the $10$ pairs $P = \{E \in \binom{[5]}{2} : s(E) < \theta\}$ and $10$ triples $T = \{F \in \binom{[5]}{3} : s(F) < \theta\}$ gives $|P| + |T| = 10$ and $\sum_{E \in P} s(E) - \sum_{F \in T} s(F) = \sum_{E \in P} s(E) - \sum_{E \notin P} (1 - s(E)) = \sum_{E \in \binom{[5]}{2}} s(E) - (10 - |P|) = 4 - |T|$ (using $\sum_{E \in \binom{[5]}{2}} s(E) = \binom{4}{1} \sum x_j = 4$). Hence for general $\lambda$,
    \[
      (\mathbf{1} \star g_\lambda)(\mathbf{x})
      = 1 - 5 + |P| - |T| - \lambda\Bigl(\sum_{E \in P} s(E) - \sum_{F \in T} s(F)\Bigr)
      = (6 - 4\lambda) + (\lambda - 2)|T(\mathbf{x})|.
    \]
    At $\mathbf{x} = (\frac{1}{5}, \dots, \frac{1}{5})$, $|T| = 0$ so non-positivity forces $\lambda \ge \frac{3}{2}$; substituting $\lambda = \frac{3}{2}$ yields the exact identity
    \[
      (\mathbf{1} \star g_{3/2})(\mathbf{x}) = -\frac{1}{2}|T(\mathbf{x})| \le 0.
    \]
    \item[\textup{($k = 6$)}] Since $5\nu > 1 - \theta$, $m = 6$. Every $2$-tuple $E$ has complement $E^c$ of size $4$ with $s(E^c) \ge 4\nu > \theta$, so $s(E) = 1 - s(E^c) < 1 - \theta$ and avoiding $[\theta, 1-\theta]$ forces $s(E) < \theta$ for all $\binom{6}{2} = 15$ pairs (total sum $\binom{5}{1}\cdot 1 = 5$). Splitting the $\binom{6}{3} = 20$ triples into $10$ complementary couples $\{F, F^c\}$ of sum $1$ places exactly $|T| = 10$ triples below $\theta$, yielding
    \[
      (\mathbf{1} \star g_{3/2})(\mathbf{x})
      = 1 - 6 + \bigl(15 - \tfrac{3}{2}\cdot 5\bigr) - 10 + \frac{3}{2}\sum_{F \in T(\mathbf{x})} s(F)
      = -\frac{15}{2} + \frac{3}{2}\sum_{F \in T(\mathbf{x})} s(F)
      < -\frac{15}{2} + 15\theta = 15\Bigl(\theta - \frac{1}{2}\Bigr) < 0.
    \]
    \item[\textup{($k = 7$)}] Since $6\nu > \frac{2}{3} > 1 - \theta$, $m = 7$. Every pair (complement size $5 \ge 5\nu > \theta$) and every triple (complement size $4 \ge 4\nu > \theta$) lies strictly below $1 - \theta$, hence strictly below $\theta$. Thus all $\binom{7}{2} = 21$ pairs (total sum $\binom{6}{1} = 6$) and all $\binom{7}{3} = 35$ triples (total sum $\binom{6}{2} = 15$) contribute, giving identically
    \[
      (\mathbf{1} \star g_{3/2})(\mathbf{x})
      = 1 - 7 + \bigl(21 - \tfrac{3}{2}\cdot 6\bigr) - \bigl(35 - \tfrac{3}{2}\cdot 15\bigr)
      = -\frac{13}{2} < 0.
    \]
  \end{enumerate}
\end{enumerate}
\end{theorem}
```

---

## Certified Deterministic Lower Bounds (`tables/fm_weighted_mobius.json`)

Every number below is **100% deterministic (zero Monte Carlo)**, using 4,000-panel monotone upper sums on exact 1D antiderivatives for $k=3$, recursive axis-aligned box interval enclosures with subsum pruning for $k \in \{4, 5, 6\}$, and the exact constant-weight $-13/2$ analytic simplex bound for $k = 7$ (with $k \ge 8$ identically zero), holding uniformly for all $\gamma \ge \frac{1}{2}$:

| $\theta$ | $\nu = 1 - 2\theta$ | Half-width $\frac{1}{2} - \theta$ | $I_{3a}^{\mathrm{ub}}$ | $I_{3b}^{\mathrm{ub}}$ | $I_4^{\mathrm{ub}}$ | $I_5^{\mathrm{ub}}$ | $I_6^{\mathrm{ub}}$ | $I_7^{\mathrm{ub}}$ | $C^-_{\mathrm{det}}(\ge \frac{1}{2}, \theta, \nu)$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `0.4400` | `0.1200` | `0.0600` | `0.506196` | `0.271824` | `0.085937` | `0.001670` | `0.000127` | `0.000036` | **`+0.134210`** |
| `0.4410` | `0.1180` | `0.0590` | `0.516819` | `0.286717` | `0.095098` | `0.002187` | `0.000213` | `0.000063` | **`+0.098903`** |
| `0.4420` | `0.1160` | `0.0580` | `0.527593` | `0.302102` | `0.105128` | `0.002791` | `0.000255` | `0.000107` | **`+0.062024`** |
| `0.4430` | `0.1140` | `0.0570` | `0.538520` | `0.317990` | `0.116110` | `0.003627` | `0.000339` | `0.000175` | **`+0.023239`** |
| `0.4435` | `0.1130` | `0.0565` | `0.544041` | `0.326126` | `0.122031` | `0.004025` | `0.000330` | `0.000223` | **`+0.003224`** |

- **Pointwise Algebraic Spot-Checks at $\theta = 0.443$:** Across all feasible simplex samples per dimension, observed $(\mathbf{1} \star g_{3/2})$ ranges match Theorem `\ref{thm:fm-g32}` with `0` violations:
  - `k = 2`: `3411` feasible checked (`min = 0.0`, `max = 0.0`)
  - `k = 3`: `2251` feasible checked (`min = -2.0`, `max = -0.342`)
  - `k = 4`: `652` feasible checked (`min = -1.983733`, `max = -0.513`)
  - `k = 5`: `77` feasible checked (`min = -2.0`, `max <= 8.88e-16`)
  - `k = 6`: `2` feasible checked (`min = -1.142447`, `max = -1.111948`)
  - `k = 7`: `1` feasible checked (`-6.5` identically)

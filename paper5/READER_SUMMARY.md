# Reader Summary — Paper 5

**Title:** *Exact Higher-Dimensional Polytopes and Breaking $\theta = 4/9$ to $\theta = 9/20$ in the Anchored Ford–Maynard Prime-Producing Sieve*  
**Author:** Amir Hossein Vahedi (Independent Researcher)  
**Predecessor:** Paper 2 Addendum ([DOI: 10.5281/zenodo.25398430](https://doi.org/10.5281/zenodo.25398430))  
**Epistemic Status:** Pure algebra & `Fraction` polytope certificates are exact; deterministic quadrature bounds (`ZERO Monte Carlo`) use IEEE-754 double outer-interval boxes with outward safety slacks (`eps = 1e-12`).

---

## 1. What Problem Does Paper 5 Solve?

In Paper 2's Addendum, a simple linear symmetric sieve weight $g_{3/2}$ broke past $\theta = 2/5$ in the anchored-at-$1/2$ Ford–Maynard prime-producing sieve (`Theorem 7.3(a)`), reaching $\theta = 0.4435$ deterministically. Two natural questions remained:
1. What is the exact polytope geometry of $H_{\mathrm{sup}}(\theta) \cap \mathbb{R}^k$ when $k \ge 8$ (especially crossing $\theta = 4/9$)?
2. Can deterministic Ford–Maynard existence cross $\theta = 4/9 = 0.444444\dots$ and reach $\theta = 9/20 = 0.4500$?

---

## 2. Main Results

1. **Exact Emptiness Thresholds $\theta_k = \frac{\lfloor k/2 \rfloor}{2\lfloor k/2 \rfloor + 1}$ (Theorem 1):**
   For every $k \ge 2$, $H_{\mathrm{sup}}(\theta) \cap \mathbb{R}^k$ opens immediately above $\theta_k$ with positive $(k-1)$-dimensional Lebesgue measure. In particular, $\theta_8 = \theta_9 = 4/9$ and $\theta_{10} = \theta_{11} = 5/11$, so $k \ge 10$ vanishes identically on $(0, 5/11]$.

2. **Unique Convex Polytope for $k = 8, 9$ on $(4/9, 5/11)$ (Theorem 2):**
   Across all `72` self-dual downward-closed $4$-subset ideals on $[8]$, exact rational two-phase simplex certificates show **only Ideal 71** is feasible below $6/13 > 5/11$. Thus $H_{\mathrm{sup}}(\theta) \cap \mathbb{R}^8$ and $\mathbb{R}^9$ each remain a single convex polytope with at most two extra linear inequalities across $(4/9, 5/11)$.

3. **No-Go Theorem for Single- and Two-Slope Linear Weights (Theorem 3):**
   Neither $g_{3/2}$ nor **any** admissible two-slope linear weight $g_{\lambda_2, \lambda_3}$ can reach $\theta = 4/9$ ($C^- \le -0.007074$ uniformly). Single-parameter quadratic weights $1 - \alpha |\mathbf{y}|_1^2$ also fail admissibility between $k = 5$ and $k = 6$.

4. **Breaking $\theta = 4/9$ All the Way to $\theta = 9/20 = 0.4500$ (Theorems 4–6 & Lemma 7):**
   - Under strict alternating Möbius sign $(-1)^{|\mathbf{y}|}g(\mathbf{y}) \in [0, 1]$: `shifted_lin` certifies $\theta = 0.4450$ (`+0.004204`), `lin_M9` certifies $\theta = 4/9$ (`+0.105069`), and **`2step_lin`** certifies **$\theta = 0.4490$ (`+0.001508`)**.
   - Using pairwise constant-sum quadratic weights `AB(a, b)` ($\sum_{i<j}(x_i + x_j) = 4$ and $\sum_{i<j}(x_i^2 + 8x_ix_j + x_j^2) = 4$ on the $5$-simplex), **`AB(-1/2, 15/2)`** is proved algebraically admissible for all $k \ge 2$ on $(2/5, 9/20]$ and deterministically certifies **$\theta = 9/20 = 0.4500$** with **$C^-_{\mathrm{det}} \ge +0.001372$** (**`+0.001432`** with $r = 4$ augmentation $g_4 = 1/3$).

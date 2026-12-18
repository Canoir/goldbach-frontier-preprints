# Reader Summary — Paper 4

**Title:** *Rectangular Exterior-Power Cartier Rank Collapse, Universal Nilpotency, and Global Zero Unit-Root Slopes for $\mathbb{F}_{p^r}[T^p]$-Cosets*  
**Author:** Amir Hossein Vahedi (Independent Researcher)  
**Epistemic Status:** **100% Unconditional** (zero unproven assumptions, zero unrefereed-preprint dependencies)

---

## 1. What Question Did Paper 1 Leave Open?

In Paper 1 ([DOI: 10.5281/zenodo.25382725](https://doi.org/10.5281/zenodo.25382725)), studying Möbius sums $S(f_0) = \sum_{\deg g < \lceil n/3 \rceil} \mu(f_0 + g^3)$ over $\mathbb{F}_3[T]$ showed that the Hasse--Witt matrix $\Psi_D^{(3)}$ on homogeneous polynomials of fixed degree has zero diagonal blocks. For small degrees ($2 \le n \le 16$), all sub-diagonal blocks also vanished for simple degree-counting reasons, forcing $P_{f_0}(T) \equiv 1 \pmod 3$ (zero $3$-adic unit-root slopes).

Starting at $n = 17$, however, the degree gap $M - 2d \ge 4$ allows potential **off-diagonal coupling** between homogeneous layers $U_0, U_1, U_2, \dots$. Paper 1 therefore asked (**Question 3.1**): *Does $\Psi_D$ stay nilpotent for every $n \ge 17$, or can non-trivial mod-$3$ Frobenius cubes $P_{f_0}(T) \equiv R(T)^3 \pmod 3$ appear at large degrees?*

---

## 2. What Does Paper 4 Prove? (Five Unconditional Theorems)

1. **Rectangular Cartier Rank Collapse for ALL Primes $p \ge 2$ (Theorem 1.1):**
   Whenever $Q \in \operatorname{im}(d/dY)$ has degree $M \le p d - 2$, every **rectangular** Cartier multiplication block $C_{d+k_1, d+k_2}^{(p)}(Q_S) : V_{d-1+k_2} \to V_{d-1+k_1}$ with $k_1 \ge k_2 \ge 0$ inherits an explicit $(k_1 + 1)$-dimensional kernel spanned by $\{Y^{pa} R_S(Y) : 0 \le a \le k_1\}$. This drops its rank to at most $d - 2 - (k_1 - k_2) \le d - 2 < d - 1$, annihilating $\bigwedge^{d-1} C_{d+k_1, d+k_2}^{(p)}(Q_S)$ and therefore **every diagonal and sub-diagonal block** of $\Psi_D^{(p)}$. Moreover, a one-line Frobenius expansion $c^p Q(Y) = \sum_{j=0}^{p-2} Y^j A_j(Y)^p$ removes all squarefree and genericity assumptions on $f_0'$.

2. **Universal Nilpotency & Semilinear $\mathbb{F}_{p^r}$-Vanishing (Theorem 1.2):**
   Every block $(k_1, k_2)$ with $k_1 \ge k_2$ vanishes identically, so $\Psi_D^{(p)}$ is strictly block upper-triangular on $\mathbb{F}_{p^r}[u]_{\le L_{\mathrm{tight}}}$ ($L_{\mathrm{tight}} = \max(0, \lfloor (M - (p-1)d)/(p-1) \rfloor)$) and nilpotent of index at most $L_{\mathrm{tight}} + 1$. Passing to extensions $\mathbb{F}_{p^r}[T]$, $\Psi_D^{(q)} = (\Psi_D^{(p)})^r$ vanishes identically whenever $r > L_{\mathrm{tight}}$ (confirmed directly at $n = 14$ over $\mathbb{F}_9[T]$, where $L_{\mathrm{tight}} = 1 < r = 2$ gives $\Psi_D^{(9)} = \mathbf{0}$).

3. **Complete Affirmative Resolution of Question 3.1 (Theorem 1.3):**
   By Katz's mod-$p$ zeta congruence applied directly to the affine double cover $X_{f_0}: z^2 = D(u)$ over $\mathbb{F}_{3^r}$ (without assuming smoothness or hyperplane general position),
   $$Z(X_{f_0}/\mathbb{F}_{3^r}; T) \equiv 1 \pmod 3, \qquad L(\mathbb{A}^d_{\mathbb{F}_{3^r}}, \mathcal{L}_{\chi_2(D)}; T) \equiv 1 \pmod 3$$
   for **every** $r \ge 1$, **every** $n \ge 2$, and **every** monic degree-$n$ $f_0 \in \mathbb{F}_{3^r}[T]$. For every generic coset, $P_{f_0/\mathbb{F}_{3^r}}(T) \equiv 1 \pmod 3$ identically: **non-trivial mod-$3$ Frobenius cubes never occur at any degree $n \ge 2$**.

4. **Equivariant Teichmüller Kummer Theorem for ALL Odd Primes $p \ge 3$ (Theorem 1.4):**
   Over $\mathbb{F}_{p^r}[T]$ for $p \ge 5$, the quadratic character $\chi_2$ does *not* match the field norm $N_{\mathbb{F}_q/\mathbb{F}_p}$ and can have non-zero mod-$p$ $L$-functions. However, decomposing the $\mu_{p-1}$-equivariant cohomology of $X_{p-1}: z^{p-1} = D(u)$ isolates $\Psi_D^{(p)}$ cleanly in the $z^{p-3}$ eigenspace (dual to the Teichmüller character $\omega^{+1}$), proving universally that
   $$L\bigl(\mathbb{A}^d_{\mathbb{F}_q}, \mathcal{L}_{\omega \circ N_{\mathbb{F}_q/\mathbb{F}_p}(D)}; T\bigr) \equiv 1 \pmod{\mathfrak{p}}, \qquad S_r(f_0; \omega) \equiv 0 \pmod{\mathfrak{p}},$$
   for every odd prime $p \ge 3$, every $q = p^r$, and every $n \ge 2$—while exhibiting explicit asymmetric $\mathbb{F}_5[T]$ ($n = 6$) and $\mathbb{F}_7[T]$ ($n = 8$) cosets where $S_r(\omega) \equiv 0 \pmod{\mathfrak{p}}$ holds whereas $S_r(\omega) \not\equiv 0 \pmod{\mathfrak{p}'}$ and $S_r(\chi_2) \not\equiv 0 \pmod{p}$.

5. **Sharp Boundary Factorization at $M = pd$ (Theorem 1.5):**
   Even right on the threshold $M = p d$ (where diagonal blocks become non-zero), every strictly sub-diagonal block ($k_1 > k_2$) still collapses to rank $\le d - 1 - (k_1 - k_2) \le d - 2$, forcing $\Psi_D^{(p)}$ to stay block upper-triangular and factoring its global characteristic determinant cleanly as $\det(1 - T\Psi_D^{(p)}) = \prod_{k \ge 0} \det(1 - T\Psi_D^{(p)}|_{U_k \to U_k})$.

---

## 3. Verification Package

Running `bash reproduce.sh` executes `verify_paper4.py` (pure Python 3 standard library, zero external dependencies) and regenerates `tables/paper4_verification.json`, certifying all rank bounds across $p \in \{2, 3, 5, 7\}$, direct Anderson-Cartier matrix conjugacy, full $\mathbb{F}_3[T]$ matrices for $n \in \{14, 17, 20\}$ (generic, non-squarefree, and Class-1 square cosets), genuine $\mathbb{F}_9[T] \setminus \mathbb{F}_3[T]$ semilinear vanishing, $\mathbb{F}_5[T]$ ($n = 6$) and $\mathbb{F}_7[T]$ ($n = 8$) Teichmüller vs. $\chi_2$ character sums, and $M = 3d = 12$ determinant factorizations.

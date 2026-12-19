# Reader Summary — Paper 6

**Title:** *Higher $p$-adic Frobenius Slopes, the Half-Slope Theorem, and Sharp Unit-Root Thresholds for Higher Teichmüller Twists on $\mathbb{F}_{p^r}[T^p]$-Cosets*  
**Author:** Amir Hossein Vahedi (Independent Researcher)  
**Predecessor:** Paper 4 ([DOI: 10.5281/zenodo.25397950](https://doi.org/10.5281/zenodo.25397950))  
**Epistemic Status:** **100% Unconditional** (all theorems proved cleanly in characteristic-$p$ / $p$-adic arithmetic with exhaustive finite-field checks).

---

## 1. What Questions Did Paper 4 Leave Open?

Paper 4 proved that the Frobenius characteristic polynomial along derivative-constant cosets $\{f_0 + g^p\}$ has **zero unit-root slopes** everywhere ($P_{f_0}(T) \equiv 1 \pmod 3$, and $L(\omega \circ N(D); T) \equiv 1 \pmod{\mathfrak{p}}$ for every odd prime $p$). Two natural questions follow immediately:
1. Over $\mathbb{F}_{3^r}[T]$, how large can the actual $3$-adic Frobenius slopes get — does the minimal $3$-adic valuation $\kappa(n) = \min_{f_0} v_3(S_1(f_0))$ grow with degree $n$, or are slopes bounded away from $0$ (say $\ge 1/2$)?
2. For $p \ge 5$ and **higher** Teichmüller powers $\omega^j$ ($2 \le j \le p - 2$), when do zero unit-root slopes persist and when do genuine unit-root eigenvalues ($\not\equiv 0 \pmod{\mathfrak{p}}$) appear?

---

## 2. Six Unconditional Theorems

1. **Log-Derivative Valuation Law (Theorem 1):** $v_{\mathfrak{p}}(S_m(f_0; \omega)) \ge 1 + v_p(m)$ universally for all odd $p \ge 3$, $q = p^r$, $n \ge 2$, and $m \ge 1$ (so $9 \mid S_3$ and $27 \mid S_9$ at $p = 3$ unconditionally).
2. **Exact Stickelberger–Ax–Katz Bound for $\omega^j$ (Theorem 2):** $v_{\mathfrak{p}}(S(D/\mathbb{F}_q; \omega^j)) \ge r \max(0, \lceil d/M - j/(p-1) \rceil)$ for any degree-$M$ polynomial $D$.
3. **The Half-Slope Theorem (Theorem 3 & Corollaries):** Whenever $M \le (p-1)d$ (all $2 \le n \le 6$ at $p = 3$ and $2 \le n \le 2p$ at $p \ge 5$), Paper 4's vanishing $[u^{(p-1)\mathbf{1}}]D = 0$ combines with Stickelberger's cyclic digit shift to prove $v_{\mathfrak{p}}(S_1(f_0/\mathbb{F}_{p^r}; \omega)) \ge \lceil r/2 \rceil$, forcing **all slopes $\ge 1/2$** and $27 \mid S_3(f_0)$ unconditionally at $p = 3, n \le 6$.
4. **Extended $r = 3$ Stickelberger–Cartier Theorem (Theorem 4):** Exhaustive cyclic elimination proves $v_3(S_1(f_0/\mathbb{F}_{27})) \ge 2$ unconditionally for **all** $2 \le n \le 12$, breaking down sharply at $d = 5, M = 13$ ($n = 14$) where exactly five $(0,1)$-block exponents survive.
5. **Equivariant Katz–Dwork Operator $\Psi_{D^j}^{(p)}$ (Theorem 5):** Isolates $\Psi_{D^j}^{(p)} = \Lambda_p^{(u)} \circ M_{D^j}$ in the $z^{p-2-j}$-eigenspace for all $1 \le j \le p - 2$.
6. **Sharp Degree Threshold & Generic Loss of Rank Collapse for $j \ge 2$ (Theorem 6):** Proves $L(\omega^j; T) \equiv 1 \pmod{\mathfrak{p}}$ whenever $jM < (p-1)d$, shows $100\%$ unit-root non-vanishing on $d=1, jM_{\max} = p-1$ starting at $n_{\min}(p,j) = 1 + \lceil (p-1)/j \rceil$ (first triple $(5,3,2)$; first non-quadratic $(5,3,3)$), and proves $Q^j \in \im(d/dY) \iff (f_0')^j \in \im(d/dT)$ — explaining both generic full rank $d-1$ when $j \ge 2$ and conditional rank collapse when $(f_0')^j \in \im(d/dT)$.

Exhaustive $\mathbb{F}_3[T]$ sweeps ($2 \le n \le 13$, plus $14 \le n \le 24$) establish $\kappa(n) = 1$ for every $n \ge 3$ and reveal $v_3(S_3) \ge 3$ across 100% of tested cosets up to $n = 14$.

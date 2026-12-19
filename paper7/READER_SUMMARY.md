# Reader Summary — Paper 7

**Title:** *Beyond Fixed-Modulus Bilinear Type-II Limits: Unified $q$-Averaged Guth–Maynard Cusp Cascades and Fixed-Modulus Trilinear Shattering of the $[1/16, 7/92)$ Dead Zone*  
**Author:** Amir Hossein Vahedi (Independent Researcher)  
**Predecessor:** Paper 3 v2 ([DOI: 10.5281/zenodo.25398574](https://doi.org/10.5281/zenodo.25398574))  
**Epistemic Status:** All rational identities and 3D simplex LP certificates (`Fraction`, zero floating point) are exact. Part 1 ($q$-averaged) Guth–Maynard gains are **explicitly conditional** on a hypothetical full $q$-aspect Guth–Maynard large-value theorem; Part 2 analyzes the fixed-$q$ Type-III envelope directly against $L_{\mathrm{Hux}}$ and $L_{\mathrm{GM}}$.

---

## 1. What Question Did Paper 3 Leave Open?

Paper 3 proved a striking fixed-$q$ bilinear Type-II limitation: Guth–Maynard large-value estimates produce zero improvement over Montgomery–Huxley across the entire short-interval range $\phi \in [1/16, 7/92)$ (and at Grimmelt's $\phi = 1/18$), creating a bilinear "dead zone." Paper 7 tests two natural escape routes:
1. Averaging over moduli $q \sim Q = X^\theta$.
2. Moving from **bilinear** ($N_1 N_2 = X$) to **trilinear** Type-III decompositions ($N_1 N_2 N_3 = X$).

---

## 2. Main Results

1. **Unified $(\phi_{\mathrm{eff}}, \beta)$ Master Law for $q$-Averaged Bilinear Type-II (Theorem 1):**
   Normalizing over $q \sim Q = X^\theta$ reveals a sharp dichotomy: holding $T = X^{1-\phi}$ fixed (Models 1a/1b) **enlarges** the dead zone ($\phi_c^{(1b)} = 7/92 + 2\theta$), whereas Gallagher-scaled $T_q = X^{1-\phi}/q$ (Model 2, $\beta = \theta$) or per-character volume scaling (Model 3, $\beta = 2\theta$) **eliminates** $[\frac{1}{16}, \frac{7}{92})$ completely under a hypothetical $q$-aspect Guth–Maynard bound — activating every higher cusp $k \ge 6$ across an explicit window and expanding Paper 3's finite $D_1$-quantization islands ($8 \le m \le 11$) to all $m \ge 8$ with $\beta > \frac{m-12}{10m}$.

2. **Fixed-$q$ Type-III Trilinear Shatters $[1/16, 7/92)$ Down to $1/20$ / $1/22$ (Theorem 2):**
   Contrary to the naive expectation that bilinear symmetry keeps $\sigma_2$ trapped at $3/4$, splitting into three smooth/arbitrary factors $(\alpha_1, \alpha_2, \alpha_3)$ locks the simultaneous triple collision onto a point inside $\sigma_2 \in (7/10, 3/4)$ where **Guth–Maynard strictly beats Huxley**. Exact rational (`Fraction`) Bland-rule 3D simplex LPs certify strict GM-over-Huxley wins (under both **T3-pure** and pair-augmented **T3-paired**) across $[1/16, 7/92)$, at $\phi = 1/18$, at $\phi = 1/20$ (`paired & pure`), and down to $\phi = 1/22$ (`pure`).

3. **Universal Failure of the Literal Product-Set Bound $f_{\mathrm{sum}}$ (Theorem 3):**
   Replacing $\min(r_1, r_2, r_3)$ by $r_1 + r_2 + r_3$ fails simultaneously for HLS, Huxley, and Guth–Maynard across all $0 < \phi < 1/5$ whenever $\alpha_i \ge 2\phi$.

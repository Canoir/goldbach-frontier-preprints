# Reader Summary — Paper 11

**Title:** Reaching the $17/500$ ($0.034$) Short-Interval Binary Goldbach Threshold Unconditionally via $81$-State Quadrilinear Guth--Maynard Dual-LP Certification  
**Author:** Amir Hossein Vahedi (Independent Researcher, ORCID: `0009-0006-4036-7052`)  
**Target Venue (Staged, `$0` Subscription):** *The Ramanujan Journal* (Springer Nature, `https://www.editorialmanager.com/rama/`)

## Key Achievements (100% Unconditional — Peer-Reviewed Inputs Only)

1. **Full-Recovery Exact `17/500 = 0.034000` Record (`[mega]`, $\theta_1 = 21/40$):**
   - Certifies $c_{\nu,\mathrm{det}}(17/525) = +0.00436 > 0 \implies$ almost all even $2n \in (X - H, X]$ satisfy $2n = p + q$ whenever **$H > X^{17/500 + \varepsilon} = X^{0.034000 + \varepsilon}$**.
   - Represents a **`41.71%` exponent reduction** below Grimmelt's peer-reviewed record $7/120 \approx 0.058333$ (and a steep drop from Paper 10's $3/76 \approx 0.039474$).
   - Tightly bracketed below by $\phi = 1/31$ ($21/620 \approx 0.033871$) at $-0.00313$ (exact gap $1/7750 \approx 0.000129$).
   - Intermediate `[mega]` milestones certified along the way: $1/28$ ($3/80 = 0.0375$, $+0.23383$), $1/29$ ($21/580$, $+0.16632$), $3/88$ ($63/1760$, $+0.13003$), $1/30$ (**$7/200 = 0.035000$**, $+0.06847$, exact $40.0\%$ below $7/120$), $2/61$ ($21/610$, $+0.02920$), and $5/154$ ($3/88 \approx 0.034091$, $+0.00972$).
2. **Pure Depth-4 Record (`[mega]`, zero Depth-2 `4p`/tree recovery, $\theta_1 = 21/40$):**
   - Certifies $c_{\nu,\mathrm{det,D4}}(1/29) = +0.02432 > 0 \implies$ **$H > X^{21/580 + \varepsilon} \approx X^{0.036207 + \varepsilon}$** at pure Depth 4 alone (tightly bracketed below by $3/88 \to 63/1760 \approx 0.035795$ at $-0.02551$, gap $21/51040$).
3. **Why It Works:**
   - **Outer $\theta_1$ Pure-$L^1$ Obstruction (Thm. 2.1):** Exact rational witness $(343/1000, 26/125, 99/500, 99/500)$ attaining $+41/1000 > 0$ proves pure-$L^1$ large-value decoupling cannot beat $\theta_1 = 21/40$ even with Guth--Maynard (2026), focusing unconditional progress on the inner exponent.
   - **81-State Quadrilinear Dual-LP (`MM-T4-GM26`, Thm. 2.2):** Keeping four distinct factors $A_0 A_1 A_2 B$ instead of merging into three preserves sub-cusp monomial lengths ($L_{\min,j} < \frac{10}{11}(T-\phi)$) and unlocks 3-prime Vinogradov--Korobov diagonal slack, paired with outward-safe $S_3$ order-statistic sorting (Lem. 2.3), 4D State-1 soundness trap witness ($+183/26000$, Rem. 2.4), a 67-tuple ($399$ expanded) set-cover bank ($69.60\%$ coverage of uncovered 4D simplex), and all 5 outward-safe Buchstab sieve sites.
4. **Independent Verification:**
   - `oracle_nodoublecount_check`: `ALL PASSED`.
   - 1T vs 16T OpenMP bit-exactness determinism gate: $\Delta_{\mathrm{D4}} = 0.0$, $\Delta_{\mathrm{4p}} = 0.0$ ($5.76\times$ speedup).
   - **`1,259 / 1,259`** exact Python `Fraction` outward-expanded ($10^{10}$) box audits PASS across 11 positive runs (`33/33` direct 3D-LP checks, `11/11` exact 81-state dual == 5D primal matches).
   - **`16 / 16`** standalone `Init`-only Lean 4 (`v4.37.1`) theorems with zero `sorry`, zero warnings, standard axioms only.

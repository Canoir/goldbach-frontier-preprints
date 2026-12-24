# Paper 11 — Reaching the $17/500$ ($0.034$) Short-Interval Binary Goldbach Threshold Unconditionally

- **Author:** Amir Hossein Vahedi (Independent Researcher)
- **ORCID:** `0009-0006-4036-7052`
- **Status:** Draft manuscript ready for author review (zero external submissions performed)

## Headline Results (100% Unconditional — Peer-Reviewed Inputs Only)

1. **Full-Recovery Exact `17/500 = 0.034000` Record (`[mega]`, 67-tuple / 399-entry `MM-T4-GM26` + 305-triple `MM-T3-GM26` + `U1`+`U2`+`U3`, $\theta_1 = 21/40$):**
   - **$\phi = 17/525$** ($c_{\mathrm{4p}} = +0.00436 > 0$) $\implies$ **$H > X^{17/500 + \varepsilon} = X^{0.034000 + \varepsilon}$** (`41.71%` exponent reduction below Grimmelt's $7/120 \approx 0.058333$, tightly bracketed below by $\phi = 1/31 \to 21/620 \approx 0.033871$ at $-0.00313$, gap $1/7750 \approx 0.000129$).
   - Certified intermediate `[mega]` milestones: $\phi = 1/28$ ($3/80 = 0.037500$, $+0.23383$), $\phi = 1/29$ ($21/580 \approx 0.036207$, $+0.16632$), $\phi = 3/88$ ($63/1760 \approx 0.035795$, $+0.13003$), $\phi = 1/30$ ($7/200 = 0.035000$, $+0.06847$, exact $40.0\%$ below $7/120$), $\phi = 2/61$ ($21/610 \approx 0.034426$, $+0.02920$), and $\phi = 5/154$ ($3/88 \approx 0.034091$, $+0.00972$).
2. **Pure Depth-4 Record (`[mega]`, zero Depth-2 `4p`/tree recovery, $\theta_1 = 21/40$):**
   - **$\phi = 1/29$** ($c_{\mathrm{D4}} = +0.02432 > 0$) $\implies$ **$H > X^{21/580 + \varepsilon} \approx X^{0.036207 + \varepsilon}$** (and $\phi = 1/28$ at $c_{\mathrm{D4}} = +0.10466 > 0$), tightly bracketed below by $\phi = 3/88 \to 63/1760 \approx 0.035795$ at $-0.02551$ (gap $21/51040 \approx 0.000411$).
3. **Exact Audits & Formalization:**
   - **1,259 / 1,259** outward-expanded (`10^10`) Python `Fraction` box audits PASS across 11 positive runs (`346` in `explore_frontier12.py`, `799` in `certify_frontier12_deep.py`, `114` in `probe_frontier12_sub0034.py`), **33 / 33** direct Bland-rule 3D-LP checks PASS, **11 / 11** exact 81-state dual == 5D primal `MM-T4-GM26` matches PASS, **1T vs 16T OpenMP bit-exactness** ($\Delta = 0.0$), plus **16** `Init`-only Lean 4 (`v4.37.1`) theorems with zero `sorry`.

## Reproduce Verification

```bash
bash reproduce.sh
```

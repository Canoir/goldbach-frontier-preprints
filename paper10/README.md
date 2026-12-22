# Paper 10 — Breaking the $1/25$ ($0.040$) Short-Interval Binary Goldbach Barrier Unconditionally

- **Author:** Amir Hossein Vahedi (Independent Researcher)
- **ORCID:** `0009-0006-4036-7052`
- **Status:** Draft manuscript ready for author review (zero external submissions performed)

## Headline Results (100% Unconditional — Peer-Reviewed Inputs Only)

1. **Full-Recovery Sub-`0.040` Record (`[mega]`, 305-triple bank, `MM-T3-GM26` + `U1`+`U2`+`U3`, $\theta_1 = 21/40$):**
   - **$\phi = 5/133$** ($c_{\mathrm{4p}} = +0.0044 > 0$) $\implies$ **$H > X^{3/76 + \varepsilon} \approx X^{0.039474}$** (32.3% exponent reduction below Grimmelt's $7/120 \approx 0.058333$, tightly bracketed below by $\phi = 3/80 \to 63/1600 = 0.039375$ at $-0.0039$).
   - Certified intermediate milestones: $\phi = 4/105$ ($1/25 = 0.040000$, $+0.0449$), $\phi = 7/184$ ($147/3680$, $+0.0402$), $\phi = 3/79$ ($63/1580$, $+0.0307$), $\phi = 2/53$ ($21/530$, $+0.0119$), $\phi = 7/186$ ($49/1240$, $+0.0063$).
2. **Pure Depth-4 Record (`[mega]`, zero Depth-2 `4p`/tree recovery, $\theta_1 = 21/40$):**
   - **$\phi = 1/26$** ($c_{\mathrm{D4}} = +0.0044 > 0$) $\implies$ **$H > X^{21/520 + \varepsilon} \approx X^{0.040385}$** (and $\phi = 2/51$ at $c_{\mathrm{D4}} = +0.0842 > 0$, overtaking Paper 9's full-recovery $7/170$ with pure Depth-4 alone).
3. **Exact Audits & Formalization:**
   - **922 / 922** outward-expanded (`10^10`) Python `Fraction` box audits PASS, **30 / 30** 3D-LP checks PASS, **10 / 10** exact primal--dual `MM-T3-GM26` matches PASS, plus **11** `Init`-only Lean 4 (`v4.37.1`) theorems with zero `sorry`.

## Contents

- `paper.tex`, `references.bib`, `paper.pdf`, `paper_print.html`
- `overleaf_upload.zip`, `reproducibility_bundle.zip`
- `READER_SUMMARY.md`, `novelty-check.md`, `reproduce.sh`, `tables/`

## Reproduce Verification

```bash
bash reproduce.sh
```

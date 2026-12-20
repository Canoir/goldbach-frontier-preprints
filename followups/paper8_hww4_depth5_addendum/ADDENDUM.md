# Frontier 9 & v2 Results — `HWW-4`/`HWW-5` Depth-5 Buchstab Transfer & `T4-paired` 4p/5p Recovery

**Source JSONs:**
- **v1 (`[hi]` grid `ds=0.0018, ngrid=110, max_ref=4`):** [`tables/frontier9_results.json`](tables/frontier9_results.json) (`1115.88s`, **`244/244`** exact `Fraction` audits, **`12/12`** direct Bland-rule 3D-LP matches)
- **v2 (`[ultra]` grid `ds=0.0014, ngrid=136, max_ref=5`, `segs3=0.0018`, `n4=60`, exhaustive 6-factor merges + partial `HWW-4`/`HWW-5` Depth-6 fallback):** [`tables/frontier9_v2_results.json`](tables/frontier9_v2_results.json) (`8980.79s`, **`384/384`** exact `Fraction` audits, **`18/18`** direct Bland-rule 3D-LP matches)
- **Combined Frontier 9 exact re-audit total:** **`628/628`** outward-expanded (`10^10`) Python `fractions.Fraction` boundary boxes passed, **`30/30`** direct Bland-rule 3D-LP exact matches, `0` failures, `0` privacy hits, ZERO Monte Carlo.

## Headline Progression vs. Grimmelt (2022) and Paper 8 (`JNTH-D-26-02239`)

| Track | Epistemic Status | Milestone | Certified `phi_a.a.` | `c_det_4p` | `H` Exp (`theta_1 = 21/40` uncond.) | `H` Exp (`theta_1 = 13/25` unref.) |
| :--- | :--- | :--- | :--- | ---: | :--- | :--- |
| **Grimmelt (2022)** | Unconditional (published) | Baseline | `1/18` | — | `7/120` (`0.058333`) | `13/225` (`0.057778`) |
| **Track 1 (`Hux + HWW`)** | **100% Unconditional** | Paper 8 `[hi]` | `1/19` | `+0.0203` | `21/380` (`0.055263`) | `26/475` (`0.054737`) |
| **Track 1 (`Hux + HWW-4/D5`)** | **100% Unconditional** | Frontier 9 v1 `[hi]` | `4/77` | `+0.0055` | `3/55` (`0.054545`) | `104/1925` (`0.054026`) |
| **Track 1 (`Hux + HWW-4/5`)** | **100% Unconditional** | **Frontier 9 v2 `[ultra]`** | **`5/97`** | **`+0.0070`** | **`21/388` (`0.054124`)** | **`26/485` (`0.053608`)** |
| **Track 3 (`CGL + HWW`)** | Cond. (`arXiv:2507.08296` + HWW) | Paper 8 std | `3/62` | `+0.0266` | `63/1240` (`0.050806`) | `39/775` (`0.050323`) |
| **Track 3 (`CGL + HWW-4/D5`)** | Cond. (`arXiv:2507.08296` + HWW) | Frontier 9 v1 `[hi]` | `1/21` | `+0.0302` | `1/20` (`0.050000`) | `26/525` (`0.049524`) |
| **Track 3 (`CGL + HWW-4/5`)** | Cond. (`arXiv:2507.08296` + HWW) | **Frontier 9 v2 `[ultra]`** | **`2/43`** | **`+0.0019`** | **`21/430` (`0.048837`)** | **`52/1075` (`0.048372`)** |

## Frontier 9 v2 (`[ultra]`) Full Sweep — Track 1 (100% Unconditional)

| `phi` | Runtime | `d2` | `d4` | **`456p`** | `HWW-4` (cert / partial / fail) | `HWW-5` sub | `H` Exp (`21/40`) | `H` Exp (`13/25` unref.) |
| :--- | ---: | ---: | ---: | ---: | :---: | ---: | :--- | :--- |
| `4/77` | `991.6s` | `-2.0479` | `-0.0475` | **`+0.0175`** | `38464 / 1875 / 17699` | `3545` | `3/55` (`0.054545`) | `104/1925` (`0.054026`) |
| `3/58` | `856.5s` | `-2.0660` | `-0.0538` | **`+0.0115`** | `39303 / 1995 / 17887` | `3858` | `63/1160` (`0.054310`) | `39/725` (`0.053793`) |
| **`5/97`** | `1016.5s` | `-2.0793` | `-0.0585` | **`+0.0070`** | `40136 / 2081 / 17941` | `4108` | **`21/388` (`0.054124`)** | **`26/485` (`0.053608`)** |
| `2/39` | `1070.6s` | `-2.0993` | `-0.0666` | `-0.0003` | `42001 / 2176 / 18206` | `4390` | `7/130` (`0.053846`) | `4/75` (`0.053333`) |

## Frontier 9 v2 (`[ultra]`) Full Sweep — Track 3 (Conditional `CGL + HWW`)

| `phi` | Runtime | `d2` | `d4` | **`456p`** | `HWW-4` (cert / partial / fail) | `HWW-5` sub | `H` Exp (`21/40`) | `H` Exp (`13/25` unref.) |
| :--- | ---: | ---: | ---: | ---: | :---: | ---: | :--- | :--- |
| `1/21` | `8729.8s` | `-2.0448` | `-0.0276` | **`+0.0462`** | `22766 / 506 / 11096` | `834` | `1/20` (`0.050000`) | `26/525` (`0.049524`) |
| **`3/64`** | `8834.6s` | `-2.2393` | `-0.0586` | **`+0.0165`** | `28846 / 695 / 12867` | `1201` | **`63/1280` (`0.049219`)** | `39/800` (`0.048750`) |
| **`2/43`** | `1810.9s` | `-2.4778` | `-0.0739` | **`+0.0019`** | `32740 / 806 / 13856` | `1450` | **`21/430` (`0.048837`)** | **`52/1075` (`0.048372`)** |
| `3/65` | `8769.3s` | `-2.5639` | `-0.0892` | `-0.0120` | `38088 / 993 / 14474` | `1817` | `63/1300` (`0.048462`) | `6/125` (`0.048000`) |

## Tightest Outward-Expanded (`10^10`) Exact `Fraction` Slacks (v2 `[ultra]`)

- **`UNCOND_4/77` (`58/58`):** `HWW-3` `-1.560e-05` (split 2), `HWW-4` `-2.265e-03` (split 2), `HWW-5` `-4.712e-02` (split 2)
- **`UNCOND_3/58` (`58/58`):** `HWW-3` `-4.848e-06` (split 2), `HWW-4` `-2.454e-03` (split 2), `HWW-5` `-4.671e-02` (split 2)
- **`UNCOND_5/97` (`58/58`):** `HWW-3` `-3.298e-05` (split 2), `HWW-4` `-2.061e-03` (split 2), `HWW-5` `-4.656e-02` (split 2)
- **`COND_1/21` (`70/70`):** `HWW-3` `-3.873e-05` (split 2), `HWW-4` `-2.689e-05` (split 3), `HWW-5` `-5.173e-02` (split 2)
- **`COND_3/64` (`70/70`):** `HWW-3` `-4.555e-05` (split 2), `HWW-4` `-3.353e-04` (split 2), `HWW-5` `-4.975e-02` (split 2)
- **`COND_2/43` (`70/70`):** `HWW-3` `-5.807e-05` (split 2), `HWW-4` `-8.470e-05` (split 3), `HWW-5` `-4.913e-02` (split 2)

*(Audit note: in v2 `[ultra]` dumps, the `60,000`-entry `saved_hww_boxes` buffer filled before `HWW-2` entries were recorded; `HWW-2` was independently audited `8/8` at `UNCOND_1/19`, `UNCOND_5/96`, `UNCOND_4/77`, and `COND_1/21` in v1 with worst slack `-3.663e-05`.)*

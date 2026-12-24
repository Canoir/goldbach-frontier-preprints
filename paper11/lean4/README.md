# Standalone `Init`-Only Lean 4 Formalization (Paper 11)

- **Toolchain:** `leanprover/lean4:v4.37.1`
- **Dependencies:** Lean 4 `Init` only (zero Mathlib, zero `sorry`, zero custom axioms)
- **Author:** Amir Hossein Vahedi (ORCID: `0009-0006-4036-7052`)

## Verified Theorems (`GoldbachSubZeroPointZeroThreeFive.lean`)

1. `gm26_four_factor_81_state_partition` — Exact $3^4 = 81$-state trichotomy and pairwise disjointness across all four monomial factors.
2. `gm26_four_factor_empty_branch_pruning` — Soundness of State-1 ($L_{\min,j} \ge T$) and State-2 ($L_{\min,j} \ge T - \phi$) empty-branch pruning.
3. `s3_descending_order_stat_monotone` — Coordinatewise monotonicity and sum conservation of the $S_3$ descending 3-prime sorting network (`mm4_box_ok` outward safety).
4. `mm_t4_gm26_vk_3prime_slack_sound` — Soundness of Case `(0,0,0,0)` 3-prime Vinogradov--Korobov all-diagonal decay.
5. `s5_4_four_block_merge_conservation` — Conservation and arbitrary-slot preservation across all $S(5,4) = 10$ pairwise 4-block merges.
6. `outer_theta1_21_40_l1_obstruction_exact` — Exact rational primal witness (`+41/1000 > 0`) proving pure-$L^1$ decoupling cannot reach $\theta_1 = 21/40$ even with Guth--Maynard (2026).
7. `gm26_4d_state1_trap_exact` — Exact 5D rational primal witness (`+183/26000 > 0` in State `[2,1,2,0]`) proving naive $2^4$-state branching is unsound.
8. `mm_t4_gm26_vk_witnesses_certified` — Exact rational 3-prime VK diagonal witnesses on all 9 audited `MM-T4-GM26` boxes (`MEGA_MM4_3/80`, `HI_1/29`, `MEGA_1/28`, `MEGA_1/29`, `MEGA_3/88`, `MEGA_1/30`, `MEGA_2/61`, `MEGA_5/154`, `MEGA_17/525`).
9. `mega_1_30_tightest_state_0212_dual_witness` — Exact 81-state dual certificate (`-449971/450000000000 < 0`) on `MEGA_1/30` (`H = 7/200 = 0.035`).
10. `mega_1_30_tightest_state_0212_primal_witness` — Exact 5D primal certificate matching `-449971/450000000000` (strong duality in Lean 4).
11. `mega_5_154_tightest_state_2201_dual_witness` — Exact 81-state dual certificate (`-8399189/8400000000000 < 0`) on `MEGA_5/154` (`H = 3/88 ~ 0.034091`).
12. `mega_5_154_tightest_state_2201_primal_witness` — Exact 5D primal certificate matching `-8399189/8400000000000` (strong duality in Lean 4).
13. `mega_17_525_tightest_state_0202_dual_witness` — Exact 81-state dual certificate (`-10079807/10080000000000 < 0`) on headline `MEGA_17/525` (`H = 17/500 = 0.034000`).
14. `mega_17_525_tightest_state_0202_primal_witness` — Exact 5D primal certificate matching `-10079807/10080000000000` (strong duality in Lean 4).
15. `paper11_pure_d4_sub_0038_exponents` — Exact Pure Depth-4 unconditional exponent chain (`1/29 -> 21/580`, bracketed by `3/88 -> 63/1760`, gap `21/51040`).
16. `paper11_full_recovery_sub_0035_exponents` — Exact full-recovery unconditional `17/500 = 0.034000` exponent chain, `1/7750` bracket gap, and `41.71%` reduction below Grimmelt's `7/120`.

## Build and Axiom Verification

```bash
lake build && lake env lean VerifyAxioms.lean
```

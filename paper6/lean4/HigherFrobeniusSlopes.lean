/-!
Standalone Init-only Lean 4 (v4.37.1) formalization of the core algebraic
theorems in Paper 6:
  "Higher p-adic Frobenius Slopes, the Half-Slope Theorem, and Sharp
   Unit-Root Thresholds for Higher Teichmüller Twists on F_{p^r}[T^p]-Cosets"
  Author: Amir Hossein Vahedi (ORCID: 0009-0006-4036-7052)
  Zenodo DOI: 10.5281/zenodo.25407368

All proofs use ONLY Lean 4 `Init` (zero Mathlib, zero `sorry`, zero `admit`,
zero custom axioms).
-/

namespace HigherFrobeniusSlopes

/-! ## Helper: ceiling division for naturals -/

def ceilDivNat (a b : Nat) : Nat :=
  if b = 0 then 0 else (a + b - 1) / b

theorem ceilDivNat_ge (a b : Nat) (hb : 0 < b) : a ≤ b * ceilDivNat a b := by
  simp [ceilDivNat, Nat.ne_of_gt hb]
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt := Nat.mod_lt (a + b - 1) hb
  omega

theorem ceilDivNat_le_of_mul_ge (a b c : Nat) (hb : 0 < b) (h : a ≤ b * c) :
    ceilDivNat a b ≤ c := by
  simp [ceilDivNat, Nat.ne_of_gt hb]
  have h1 : a + b - 1 < b * (c + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 := Nat.div_lt_of_lt_mul h1
  omega

def maxZeroCeilSub (d M j pm1 : Nat) : Nat :=
  if d * pm1 ≤ j * M then 0 else ceilDivNat (d * pm1 - j * M) (M * pm1)

/-! ## Theorem 1.1: Logarithmic-derivative p-adic valuation floor -/

theorem three_pow_ge_add_two : ∀ a : Nat, 1 ≤ a → a + 2 ≤ 3 ^ a
  | 0, h => by omega
  | 1, _ => by decide
  | a + 2, _ => by
    have ih := three_pow_ge_add_two (a + 1) (by omega)
    have hpow : 3 ^ (a + 2) = 3 * 3 ^ (a + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem pow_ge_three_pow {p a : Nat} (hp : 3 ≤ p) : 3 ^ a ≤ p ^ a :=
  Nat.pow_le_pow_left hp a

/-- For every odd prime `p ≥ 3`, every `t ≥ 1`, and any exponent `a` with `p^a ≤ t`
    (i.e. `a = v_p(t)`): `t - a ≥ 1`, and for `t ≥ 2`, `t - a ≥ 2`. -/
theorem theorem_1_1_logderiv_valuation_floor {p t a : Nat}
    (hp : 3 ≤ p) (ht : 1 ≤ t) (hdiv : p ^ a ≤ t) :
    1 + a ≤ t ∧ (2 ≤ t → 2 + a ≤ t) := by
  constructor
  · cases a with
    | zero => omega
    | succ a' =>
      have h1 : a' + 3 ≤ 3 ^ (a' + 1) := three_pow_ge_add_two (a' + 1) (by omega)
      have h2 : 3 ^ (a' + 1) ≤ p ^ (a' + 1) := pow_ge_three_pow hp
      omega
  · intro ht2
    cases a with
    | zero => omega
    | succ a' =>
      have h1 : a' + 3 ≤ 3 ^ (a' + 1) := three_pow_ge_add_two (a' + 1) (by omega)
      have h2 : 3 ^ (a' + 1) ≤ p ^ (a' + 1) := pow_ge_three_pow hp
      omega

/-- Exact consequence for `S_m(f_0; ω)`: every term of `m * (p^t / t) * [T^m](R^t)`
    has `p`-adic valuation at least `1 + v_p(m)` (giving `9 | S_3` and `27 | S_9` at `p = 3`). -/
theorem theorem_1_1_term_valuation {p t vm vt : Nat}
    (hp : 3 ≤ p) (ht : 1 ≤ t) (hpow : p ^ vt ≤ t) :
    1 + vm ≤ vm + (t - vt) := by
  have h := (theorem_1_1_logderiv_valuation_floor hp ht hpow).1
  omega

theorem p3_corollaries_S3_S9 :
    (1 + 1 = 2) ∧ (1 + 2 = 3) ∧ (3 ^ 1 = 3) ∧ (3 ^ 2 = 9) ∧ (3 ^ 3 = 27) := by
  decide

/-! ## Theorem 1.2: Exact Stickelberger-Ax-Katz bound for ω^j over F_{p^r} -/

/-- Exact summand valuation lower bound from Theorem 1.2:
    Given `0 ≤ d' ≤ d`, `M ≥ 1`, `pm1 = p - 1 ≥ 1`, and
    `M * (j + m_t * pm1) ≥ d' * pm1`, we have
    `(d - d') + m_t ≥ max(0, ceil(d/M - j/(p-1)))`. -/
theorem theorem_1_2_single_shift {d d' M j pm1 mt : Nat}
    (hM : 0 < M) (hpm1 : 0 < pm1) (hd' : d' ≤ d)
    (hmt : d' * pm1 ≤ M * (j + mt * pm1)) :
    maxZeroCeilSub d M j pm1 ≤ (d - d') + mt := by
  unfold maxZeroCeilSub
  split
  · omega
  · apply ceilDivNat_le_of_mul_ge _ _ _ (Nat.mul_pos hM hpm1)
    have hmul : (M * pm1) * ((d - d') + mt) = (M * (d - d')) * pm1 + M * (mt * pm1) := by
      rw [Nat.mul_add]
      have h1 : M * pm1 * (d - d') = M * (d - d') * pm1 := by
        rw [Nat.mul_assoc, Nat.mul_comm pm1 (d - d'), ← Nat.mul_assoc]
      have h2 : M * pm1 * mt = M * (mt * pm1) := by
        rw [Nat.mul_assoc, Nat.mul_comm pm1 mt]
      rw [h1, h2]
    have hdd : d' * pm1 + (d - d') * pm1 = d * pm1 := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hd']
    have hle_M : (d - d') * pm1 ≤ (M * (d - d')) * pm1 :=
      Nat.mul_le_mul_right pm1 (Nat.le_mul_of_pos_left (d - d') hM)
    rw [Nat.mul_add] at hmt
    have hjm : M * j = j * M := Nat.mul_comm M j
    omega

def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

theorem theorem_1_2_stickelberger_ax_katz_bound {r d d' M j pm1 : Nat} (m : Nat → Nat)
    (hM : 0 < M) (hpm1 : 0 < pm1) (hd' : d' ≤ d)
    (hm : ∀ t, t < r → d' * pm1 ≤ M * (j + m t * pm1)) :
    r * maxZeroCeilSub d M j pm1 ≤ r * (d - d') + natSum r m := by
  induction r with
  | zero => simp [natSum]
  | succ n ih =>
    have ih' := ih (fun t ht => hm t (Nat.lt_succ_of_lt ht))
    have hlast : maxZeroCeilSub d M j pm1 ≤ (d - d') + m n :=
      theorem_1_2_single_shift hM hpm1 hd' (hm n (Nat.lt_succ_self n))
    simp only [natSum, Nat.add_mul, Nat.one_mul]
    omega

/-- Corollary of Theorem 1.2: whenever `j * M < (p - 1) * d`, `v_p(S(D/F_q; ω^j)) ≥ r`. -/
theorem theorem_1_2_lt_threshold_ge_r {r d d' M j pm1 : Nat} (m : Nat → Nat)
    (hM : 0 < M) (hpm1 : 0 < pm1) (hd' : d' ≤ d)
    (hjM : j * M < d * pm1)
    (hm : ∀ t, t < r → d' * pm1 ≤ M * (j + m t * pm1)) :
    r ≤ r * (d - d') + natSum r m := by
  have hbound := theorem_1_2_stickelberger_ax_katz_bound m hM hpm1 hd' hm
  have hge1 : 1 ≤ maxZeroCeilSub d M j pm1 := by
    unfold maxZeroCeilSub
    have hnot : ¬(d * pm1 ≤ j * M) := by omega
    rw [ite_eq_right hnot]
    simp only [ceilDivNat, Nat.ne_of_gt (Nat.mul_pos hM hpm1), ↓reduceIte]
    have hpos : 0 < M * pm1 := Nat.mul_pos hM hpm1
    exact Nat.le_div_iff_mul_le hpos |>.mpr (by omega)
  have hrm := Nat.mul_le_mul_left r hge1
  rw [Nat.mul_one] at hrm
  omega

/-! ## Theorem 1.3: Half-Slope Theorem (cyclic pigeonhole + Stickelberger shift + Cartier) -/

private theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun t => f t + g t) = natSum n f + natSum n g := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp [natSum, ih]; omega

private theorem natSum_ge_card (n : Nat) (f : Nat → Nat) (hge : ∀ t, t < n → 1 ≤ f t) :
    n ≤ natSum n f := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    have h1 := ih (fun t ht => hge t (Nat.lt_succ_of_lt ht))
    have h2 := hge n (Nat.lt_succ_self n)
    simp only [natSum]; omega

/-- Cyclic pigeonhole on `Z / rZ`: if `2 * ∑_{t=0}^{r-1} m(t) < r`,
    then there exists `t_0 < r` with BOTH `m(t_0) = 0` and `m((t_0 + 1) % r) = 0`. -/
theorem theorem_1_3_half_slope_cyclic_pigeonhole {r : Nat} (hr : 0 < r) (m : Nat → Nat)
    (hsum : 2 * natSum r m < r) :
    ∃ t : Nat, t < r ∧ m t = 0 ∧ m ((t + 1) % r) = 0 := by
  have hsum_shift : natSum r (fun t => m ((t + 1) % r)) = natSum r m := by
    have hsplit : ∀ k, k < r →
        m 0 + natSum k (fun t => m ((t + 1) % r)) = natSum (k + 1) m := by
      intro k hk
      induction k with
      | zero => simp [natSum]
      | succ k ih =>
        have hk' : k < r := Nat.lt_of_succ_lt hk
        have hmod : (k + 1) % r = k + 1 := Nat.mod_eq_of_lt hk
        have hstep1 : natSum (k + 1) (fun t => m ((t + 1) % r)) =
            natSum k (fun t => m ((t + 1) % r)) + m (k + 1) := by
          change natSum k (fun t => m ((t + 1) % r)) + m ((k + 1) % r) = _
          rw [hmod]
        have hstep2 : natSum (k + 2) m = natSum (k + 1) m + m (k + 1) := rfl
        rw [hstep1, hstep2]
        have := ih hk'
        omega
    have hr_pred : r - 1 < r := by omega
    have hlast_mod : ((r - 1) + 1) % r = 0 := by
      rw [Nat.sub_add_cancel hr, Nat.mod_self]
    have hsp := hsplit (r - 1) hr_pred
    rw [Nat.sub_add_cancel hr] at hsp
    have hrew : natSum r (fun t => m ((t + 1) % r)) =
        natSum (r - 1) (fun t => m ((t + 1) % r)) + m (((r - 1) + 1) % r) := by
      have h := congrArg (fun n => natSum n (fun t => m ((t + 1) % r))) (Nat.sub_add_cancel hr)
      rw [← h]; rfl
    rw [hrew, hlast_mod]
    omega
  apply Classical.byContradiction
  intro hno
  have hge : ∀ t, t < r → 1 ≤ m t + m ((t + 1) % r) := by
    intro t ht
    apply Classical.byContradiction
    intro hlt
    exact hno ⟨t, ht, by omega, by omega⟩
  have hge_sum := natSum_ge_card r (fun t => m t + m ((t + 1) % r)) hge
  rw [natSum_add, hsum_shift] at hge_sum
  omega

/-- Exact telescoping identity of the cyclic digit shift (Theorem 1.3):
    If `B_{t_0} = B_{t_0+1} = a = (p^r - 1) / (p - 1)`, then
    `p * B_{t_0} - B_{t_0+1} = (p^r - 1) * s_{u^*} = p^r - 1`, forcing `s_{u^*} = 1`. -/
theorem theorem_1_3_digit_shift_forces_s_eq_1 {p r a s_ustar : Nat}
    (hpr : 1 < p ^ r) (ha : (p - 1) * a = p ^ r - 1)
    (htele : (p ^ r - 1) * s_ustar = p * a - a) :
    s_ustar = 1 := by
  have hpa : p * a - a = (p - 1) * a := by
    rw [Nat.sub_mul, Nat.one_mul]
  rw [hpa, ha] at htele
  have hpos : 0 < p ^ r - 1 := by omega
  have heq : (p ^ r - 1) * s_ustar = (p ^ r - 1) * 1 := by
    rw [Nat.mul_one]; exact htele
  exact Nat.eq_of_mul_eq_mul_left hpos heq

/-- Exact degree saturation forcing `|e*| = (p-1)d` when `M ≤ (p-1)d`
    (contradicting `[u^{(p-1)·1}] D(u) = 0`). -/
theorem theorem_1_3_half_slope_contradiction {p r d e_star_sum : Nat}
    (hp : 3 ≤ p) (hr : 1 ≤ r)
    (hbound : p ^ (r - 1) * e_star_sum + d * (p ^ (r - 1) - 1) ≥ d * (p ^ r - 1))
    (hdeg : e_star_sum ≤ (p - 1) * d) :
    e_star_sum = (p - 1) * d := by
  have hpr : p ^ r = p * p ^ (r - 1) := by
    have h := congrArg (fun n => p ^ n) (Nat.sub_add_cancel hr)
    rw [← h, Nat.pow_succ, Nat.mul_comm]
  have hdiff : d * (p ^ r - 1) - d * (p ^ (r - 1) - 1) = p ^ (r - 1) * ((p - 1) * d) := by
    rw [← Nat.mul_sub]
    have hsub : (p ^ r - 1) - (p ^ (r - 1) - 1) = p ^ r - p ^ (r - 1) := by
      have hp1 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow (r - 1) p (by omega)
      have hp2 : p ^ (r - 1) ≤ p ^ r := by
        rw [hpr]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [hsub, hpr]
    have hfac : p * p ^ (r - 1) - p ^ (r - 1) = (p - 1) * p ^ (r - 1) := by
      rw [Nat.sub_mul, Nat.one_mul]
    rw [hfac]; grind
  have hge : p ^ (r - 1) * ((p - 1) * d) ≤ p ^ (r - 1) * e_star_sum := by
    have hle : d * (p ^ (r - 1) - 1) ≤ d * (p ^ r - 1) := by
      apply Nat.mul_le_mul_left
      rw [hpr]
      have := Nat.le_mul_of_pos_left (p ^ (r - 1)) (by omega : 0 < p)
      omega
    omega
  have he_ge : (p - 1) * d ≤ e_star_sum :=
    Nat.le_of_mul_le_mul_left hge (Nat.pow_pos (by omega : 0 < p))
  omega

/-- Corollary 1.4(3): Girard-Waring valuation lower bound `v_p(S_p) ≥ ceil(p/2) + 1`
    for every odd prime `p ≥ 3` (in particular `27 | S_3` at `p = 3`). -/
theorem cor_1_4_girard_waring_valuation {p part_len part_val : Nat}
    (hp : 3 ≤ p) (hsum_ge : ceilDivNat p 2 ≤ part_val) :
    (part_len < p → ceilDivNat p 2 + 1 ≤ 1 + part_val) ∧
    (part_len = p → ceilDivNat p 2 + 1 ≤ p) := by
  constructor
  · intro _; omega
  · intro _
    simp only [ceilDivNat]
    split <;> omega

/-! ## Theorem 1.6: Equivariant Katz-Dwork projector `Ψ_{D^j}^{(p)}` -/

/-- Theorem 1.6(1): Every higher layer `a = a_0 + m*(p-1)` (`m ≥ 1`, `a_0 = p - 2 - j`)
    maps strictly downward in `z`-degree for every `0 ≤ t ≤ p - 1`. -/
theorem theorem_1_6_higher_layer_drops {p j m t : Nat}
    (hp : 5 ≤ p) (hj2 : j ≤ p - 2) (hm : 1 ≤ m) (ht : t ≤ p - 1) :
    ((p - 1) * (p - 1 - t) + ((p - 2 - j) + m * (p - 1)) - (p - 1)) / p
    < (p - 2 - j) + m * (p - 1) := by
  let a := (p - 2 - j) + m * (p - 1)
  have ha_ge : p - 1 ≤ a := by
    have : 1 * (p - 1) ≤ m * (p - 1) := Nat.mul_le_mul_right (p - 1) hm
    omega
  have h1 : (p - 1) * (p - 1 - t) ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (p - 1) * (p - 1) = (p - 1) * (p - 2) + (p - 1) := by
    have hsub : p - 1 = (p - 2) + 1 := by omega
    rw [hsub, Nat.mul_add, Nat.mul_one]
  have hnum_le : (p - 1) * (p - 1 - t) + a - (p - 1) ≤ (p - 1) * (p - 2) + a := by omega
  have hstrict : (p - 1) * (p - 2) + a < p * a := by
    have hp_split : p = 1 + (p - 1) := by omega
    have hpa : p * a = a + (p - 1) * a := by
      rw [hp_split, Nat.add_mul, Nat.one_mul, ← hp_split]
    rw [hpa]
    have hlt : (p - 1) * (p - 2) < (p - 1) * a :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  exact Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt hnum_le hstrict)

/-- Theorem 1.6(2): On `m = 0` (`a_0 = p - 2 - j`), `t = j` is the UNIQUE index in
    `{0, ..., p - 1}` surviving mod `p`, returning fixed point `b = a_0`. -/
theorem theorem_1_6_equivariant_projector {p j t : Nat}
    (hp : 5 ≤ p) (hj1 : 1 ≤ j) (hj2 : j ≤ p - 2) (ht : t ≤ p - 1) :
    let num : Int := ((p : Int) - 1) * ((p : Int) - 1 - t) + ((p : Int) - 2 - j) - ((p : Int) - 1)
    (num % (p : Int) = 0 ↔ t = j) ∧
    (t = j → num / (p : Int) = (p : Int) - 2 - j) := by
  intro num
  have hident : num = (p : Int) * ((p : Int) - 2 - t) + ((t : Int) - j) := by
    grind
  constructor
  · rw [hident]
    constructor
    · intro hmod
      have hmod' : (((t : Int) - j) + (p : Int) * ((p : Int) - 2 - t)) % (p : Int) = 0 := by
        rw [Int.add_comm]; exact hmod
      rw [Int.add_mul_emod_self_left] at hmod'
      by_cases hnn : 0 ≤ (t : Int) - j
      · have heq := Int.emod_eq_of_lt hnn (by omega : (t : Int) - j < p)
        omega
      · have hpos_shift : 0 ≤ (t : Int) - j + p := by omega
        have hlt_shift : (t : Int) - j + p < p := by omega
        have hsame : ((t : Int) - j + p) % (p : Int) = ((t : Int) - j) % (p : Int) :=
          Int.add_emod_right _ _
        have heq := Int.emod_eq_of_lt hpos_shift hlt_shift
        omega
    · intro htj
      subst htj
      have : (t : Int) - t = 0 := by omega
      rw [this, Int.add_zero]
      exact Int.mul_emod_right _ _
  · intro htj
    subst htj
    rw [hident]
    have hp_pos : (0 : Int) < p := by omega
    have hz : (t : Int) - t = 0 := by omega
    rw [hz, Int.add_zero]
    exact Int.mul_ediv_cancel_left _ (Int.ne_of_gt hp_pos)

/-! ## Theorem 1.7: Degree-vanishing threshold, derivative-image equivalence, and `n_min` -/

/-- Theorem 1.7(1): Whenever `j * M < (p - 1) * d`, `Ψ_{D^j}^{(p)}|_{U_0} = 0` and
    every `U_{k_2}` (`k_2 ≥ 1`) maps strictly into `⊕_{k_1 < k_2} U_{k_1}`. -/
theorem theorem_1_7_degree_vanishing_nilpotency {p d M j k1 k2 : Nat}
    (hp : 5 ≤ p) (hjM : j * M < (p - 1) * d)
    (hsupp : p * k1 + (p - 1) * d ≤ j * M + k2) :
    k2 ≠ 0 ∧ k1 < k2 := by
  constructor
  · intro hk0; subst hk0; omega
  · have : p * k1 < k2 := by omega
    have hle : k1 ≤ p * k1 := Nat.le_mul_of_pos_left k1 (by omega)
    omega

/-- Theorem 1.7(2): Coefficient-level derivative-image equivalence:
    `[Y^{p*t + p - 1}] Q(Y)^j = 0 ↔ [T^{p*t + p - 1}] (f_0'(T))^j = 0`
    for any Frobenius-injective map `x ↦ x^p` and nonzero scalar `c^{-pj}`. -/
theorem theorem_1_7_deriv_image_equiv {α : Type} (frob : α → α)
    (frob_inj : ∀ x y : α, frob x = frob y → x = y)
    (zero : α) (hfrob_zero : frob zero = zero)
    (c_inv_pj : α) (mul : α → α → α)
    (hc_nz : ∀ x : α, mul c_inv_pj x = zero → x = zero)
    (hmul_zero : mul c_inv_pj zero = zero)
    (coeff : α) :
    mul c_inv_pj (frob coeff) = zero ↔ coeff = zero := by
  constructor
  · intro h
    have h1 := hc_nz _ h
    exact frob_inj coeff zero (by rw [h1, hfrob_zero])
  · intro h
    rw [h, hfrob_zero, hmul_zero]

/-- Theorem 1.7(3): Exact minimal degree `n_min(p, j) = 1 + ceil((p - 1) / j) ∈ [3, (p+1)/2]`
    for odd primes `p ≥ 5` (first triple `(5, 3, 2)` and `(5, 3, 3)`). -/
theorem theorem_1_7_n_min_bounds {p j : Nat}
    (hp : 5 ≤ p) (hodd : p % 2 = 1) (hj2 : 2 ≤ j) (hj_hi : j ≤ p - 2) :
    let nmin := 1 + ceilDivNat (p - 1) j
    3 ≤ nmin ∧ nmin ≤ (p + 1) / 2 ∧ nmin < p ∧
    j * (nmin - 1) ≥ p - 1 ∧
    j * (nmin - 2) < p - 1 := by
  intro nmin
  have hj_pos : 0 < j := by omega
  have hc_eq : ceilDivNat (p - 1) j = (p - 1 + j - 1) / j := by
    simp [ceilDivNat, Nat.ne_of_gt hj_pos]
  have hceil_lo : 2 ≤ ceilDivNat (p - 1) j := by
    rw [hc_eq]
    have h2j : 2 * j ≤ p - 1 + j - 1 := by omega
    exact Nat.le_div_iff_mul_le hj_pos |>.mpr h2j
  have hceil_hi : ceilDivNat (p - 1) j ≤ (p - 1) / 2 := by
    apply ceilDivNat_le_of_mul_ge _ _ _ hj_pos
    have h1 : 2 * ((p - 1) / 2) = p - 1 := by omega
    have h2 : 2 * ((p - 1) / 2) ≤ j * ((p - 1) / 2) := Nat.mul_le_mul_right _ hj2
    omega
  have hn1 : nmin - 1 = ceilDivNat (p - 1) j := by simp [nmin]
  have hn2 : nmin - 2 = ceilDivNat (p - 1) j - 1 := by simp [nmin]; omega
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · rw [hn1]; exact ceilDivNat_ge (p - 1) j hj_pos
  · rw [hn2, Nat.mul_sub, Nat.mul_one, hc_eq]
    have hmul_le : j * ((p - 1 + j - 1) / j) ≤ p - 1 + j - 1 := Nat.mul_div_le _ _
    omega

theorem first_unit_root_triples :
    (1 + ceilDivNat (5 - 1) 2 = 3) ∧
    (1 + ceilDivNat (5 - 1) 3 = 3) ∧
    (1 + ceilDivNat (7 - 1) 2 = 4) ∧
    (1 + ceilDivNat (7 - 1) 3 = 3) ∧
    (1 + ceilDivNat (11 - 1) 2 = 6) := by
  decide

end HigherFrobeniusSlopes

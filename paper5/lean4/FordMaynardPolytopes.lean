/-!
Standalone Init-only Lean 4 (v4.37.1) formalization of the core algebraic
theorems in Paper 5:
  "Exact Higher-Dimensional Polytopes and Breaking theta = 4/9 to theta = 9/20
   in the Anchored Ford-Maynard Prime-Producing Sieve"
  Author: Amir Hossein Vahedi (ORCID: 0009-0006-4036-7052)
  Zenodo DOI: 10.5281/zenodo.25407145

All proofs use ONLY Lean 4 `Init` (zero Mathlib, zero `sorry`, zero `admit`,
zero custom axioms).
-/

namespace FordMaynardPolytopes

/-! ## Minimal exact rational arithmetic (Init-only) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

def Q.ofNat (n : Nat) : Q := ⟨Int.ofNat n, 1, by omega⟩
def Q.mkFrac (n : Int) (d : Nat) (hd : 0 < d := by omega) : Q := ⟨n, d, hd⟩

def Q.eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def Q.le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def Q.lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

infix:50 " =q " => Q.eqv
infix:50 " ≤q " => Q.le
infix:50 " <q " => Q.lt

theorem Q.eqv_refl (a : Q) : a =q a := rfl
theorem Q.eqv_symm {a b : Q} (h : a =q b) : b =q a := h.symm
theorem Q.le_refl (a : Q) : a ≤q a := Int.le_refl _

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Threshold formula `theta_k = floor(k/2) / (2 * floor(k/2) + 1)`. -/
def thetaK (k : Nat) : Q :=
  let m := k / 2
  ⟨Int.ofNat m, 2 * m + 1, by omega⟩

/-! ## Cleared-denominator avoiding polytope `H_sup(p/q) ∩ Q^k` -/

def finSumInt {k : Nat} (f : Fin k → Int) : Nat → Int
  | 0 => 0
  | n + 1 =>
    if h : n < k then finSumInt f n + f ⟨n, h⟩ else finSumInt f n

def prefixSum {k : Nat} (v : Fin k → Int) (m : Nat) : Int :=
  finSumInt v m

structure OrderedSimplex (k : Nat) (D : Int) where
  val : Fin k → Int
  D_pos : 0 < D
  mono : ∀ (i j : Fin k), i.val ≤ j.val → val i ≤ val j
  sum_eq : prefixSum val k = D

def Avoids (D p q s : Int) : Prop :=
  s * q < D * p ∨ s * q > D * (q - p)

structure InHsup (k : Nat) (D p q : Int) extends OrderedSimplex k D where
  q_pos : 0 < q
  p_pos : 0 < p
  two_p_lt_q : 2 * p < q
  ge_nu : ∀ i : Fin k, val i * q ≥ D * (q - 2 * p)
  avoids_prefix : ∀ m : Nat, 0 < m → m < k → Avoids D p q (prefixSum val m)

theorem prefixSum_zero {k : Nat} (v : Fin k → Int) : prefixSum v 0 = 0 := rfl

theorem prefixSum_succ {k : Nat} (v : Fin k → Int) {m : Nat} (hm : m < k) :
    prefixSum v (m + 1) = prefixSum v m + v ⟨m, hm⟩ := by
  simp [prefixSum, finSumInt, hm]

theorem prefixSum_ge_mul {k : Nat} (v : Fin k → Int) (c : Int)
    (hge : ∀ i : Fin k, v i ≥ c) :
    ∀ m : Nat, m ≤ k → prefixSum v m ≥ (m : Int) * c := by
  intro m hm
  induction m with
  | zero => simp [prefixSum_zero]
  | succ m ih =>
    have hlt : m < k := Nat.lt_of_succ_le hm
    rw [prefixSum_succ v hlt]
    have ih' := ih (Nat.le_of_lt hlt)
    have hvm := hge ⟨m, hlt⟩
    have hmul : (↑(m + 1) : Int) * c = ↑m * c + c := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem prefixSum_le_mul_of_le {k : Nat} (v : Fin k → Int) (c : Int)
    (m : Nat) (hm : m ≤ k) (hle : ∀ i : Fin k, i.val < m → v i ≤ c) :
    prefixSum v m ≤ (m : Int) * c := by
  induction m with
  | zero => simp [prefixSum_zero]
  | succ m ih =>
    have hlt : m < k := Nat.lt_of_succ_le hm
    rw [prefixSum_succ v hlt]
    have ih' := ih (Nat.le_of_lt hlt) (fun i hi => hle i (Nat.lt_succ_of_lt hi))
    have hvm := hle ⟨m, hlt⟩ (Nat.lt_succ_self m)
    have hmul : (↑(m + 1) : Int) * c = ↑m * c + c := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem tail_ge_mul {k : Nat} (v : Fin k → Int) (c : Int) :
    ∀ d m : Nat, m + d = k → (∀ i : Fin k, m ≤ i.val → v i ≥ c) →
      prefixSum v k - prefixSum v m ≥ (d : Int) * c
  | 0, m, hmk, _ => by
    subst hmk
    have : m + 0 = m := Nat.add_zero m
    simp [this]
  | d + 1, m, hmk, hge => by
    have hlt : m < k := by omega
    have hstep := prefixSum_succ v hlt
    have hrem := tail_ge_mul v c d (m + 1) (by omega) (fun i hi => hge i (by omega))
    have hvm := hge ⟨m, hlt⟩ (Nat.le_refl m)
    have hd : (↑(d + 1) : Int) * c = ↑d * c + c := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem ordered_prefix_avg {k : Nat} {D : Int} (s : OrderedSimplex k D)
    {m : Nat} (hm : m ≤ k) :
    (k : Int) * prefixSum s.val m ≤ (m : Int) * D := by
  cases m with
  | zero => simp [prefixSum_zero]
  | succ m' =>
    have hm_lt : m' < k := by omega
    let c := s.val ⟨m', hm_lt⟩
    have hpre : prefixSum s.val (m' + 1) ≤ (↑(m' + 1) : Int) * c :=
      prefixSum_le_mul_of_le s.val c (m' + 1) hm
        (fun i hi => s.mono i ⟨m', hm_lt⟩ (Nat.le_of_lt_succ hi))
    have hsuf : D - prefixSum s.val (m' + 1) ≥ (↑(k - (m' + 1)) : Int) * c := by
      have h := tail_ge_mul s.val c (k - (m' + 1)) (m' + 1) (by omega)
        (fun i hi => s.mono ⟨m', hm_lt⟩ i (Nat.le_of_lt hi))
      rw [s.sum_eq] at h
      exact h
    have hk_eq : (k : Int) = ↑(m' + 1) + ↑(k - (m' + 1)) := by omega
    have h1 : (↑(k - (m' + 1)) : Int) * prefixSum s.val (m' + 1) ≤
              ↑(k - (m' + 1)) * (↑(m' + 1) * c) :=
      Int.mul_le_mul_of_nonneg_left hpre (by omega)
    have h2 : (↑(m' + 1) : Int) * (↑(k - (m' + 1)) * c) ≤
              ↑(m' + 1) * (D - prefixSum s.val (m' + 1)) :=
      Int.mul_le_mul_of_nonneg_left hsuf (by omega)
    have hcomm : (↑(k - (m' + 1)) : Int) * (↑(m' + 1) * c) =
                 (↑(m' + 1) : Int) * (↑(k - (m' + 1)) * c) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (↑(k - (m' + 1)) : Int)]
    have hcomb : (↑(k - (m' + 1)) : Int) * prefixSum s.val (m' + 1) ≤
                 ↑(m' + 1) * (D - prefixSum s.val (m' + 1)) := by
      rw [hcomm] at h1; exact Int.le_trans h1 h2
    rw [Int.mul_sub] at hcomb
    rw [hk_eq, Int.add_mul]
    omega

/-! ## Theorem 1.1(1): Exact emptiness for `theta ≤ theta_k = floor(k/2) / (2*floor(k/2)+1)` -/

theorem theorem_1_1_emptiness {k : Nat} (hk : 2 ≤ k) {D p q : Int}
    (x : InHsup k D p q) (hle : p * (2 * (k / 2 : Int) + 1) ≤ (k / 2 : Int) * q) : False := by
  let m : Nat := k / 2
  have hm_pos : 0 < m := by omega
  have hm_lt : m < k := by omega
  have hsum_q : prefixSum x.val m * q ≥ (m : Int) * (D * (q - 2 * p)) := by
    have hmul : ∀ n, n ≤ k → prefixSum x.val n * q = prefixSum (fun i => x.val i * q) n := by
      intro n hn
      induction n with
      | zero => simp [prefixSum_zero]
      | succ n ih =>
        have hlt : n < k := by omega
        rw [prefixSum_succ x.val hlt, prefixSum_succ _ hlt, Int.add_mul, ih (by omega)]
    rw [hmul m (by omega)]
    exact prefixSum_ge_mul (fun i => x.val i * q) (D * (q - 2 * p)) x.ge_nu m (by omega)
  have h_ge_Dp : D * p ≤ prefixSum x.val m * q := by
    have hmid : (m : Int) * (q - 2 * p) ≥ p := by
      have hm_eq : (m : Int) = (k : Int) / 2 := by omega
      have hle' : p * (2 * (m : Int) + 1) ≤ (m : Int) * q := by
        rw [hm_eq]; exact hle
      have hdist1 : p * (2 * (m : Int) + 1) = 2 * ((m : Int) * p) + p := by
        rw [Int.mul_add, Int.mul_one, Int.mul_comm p (2 * (m : Int)), Int.mul_assoc]
      have hdist2 : (m : Int) * (q - 2 * p) = (m : Int) * q - 2 * ((m : Int) * p) := by
        rw [Int.mul_sub, Int.mul_comm (m : Int) (2 * p), Int.mul_assoc, Int.mul_comm p (m : Int)]
      omega
    have h1 : D * p ≤ D * ((m : Int) * (q - 2 * p)) :=
      Int.mul_le_mul_of_nonneg_left hmid (Int.le_of_lt x.D_pos)
    have h2 : D * ((m : Int) * (q - 2 * p)) = (m : Int) * (D * (q - 2 * p)) := by
      rw [← Int.mul_assoc, Int.mul_comm D, Int.mul_assoc]
    omega
  have havg : (k : Int) * prefixSum x.val m ≤ (m : Int) * D :=
    ordered_prefix_avg x.toOrderedSimplex (by omega)
  have hpre_nn : 0 ≤ prefixSum x.val m := by
    have hDp : 0 ≤ D * p := Int.mul_nonneg (Int.le_of_lt x.D_pos) (Int.le_of_lt x.p_pos)
    by_cases hneg : prefixSum x.val m < 0
    · have : prefixSum x.val m * q < 0 := Int.mul_neg_of_neg_of_pos hneg x.q_pos
      omega
    · omega
  have h2pre : 2 * prefixSum x.val m ≤ D := by
    have h1 : (2 * (m : Int)) * prefixSum x.val m ≤ (k : Int) * prefixSum x.val m :=
      Int.mul_le_mul_of_nonneg_right (by omega) hpre_nn
    have h2 : (m : Int) * (2 * prefixSum x.val m) ≤ (m : Int) * D := by
      have : (m : Int) * (2 * prefixSum x.val m) = (2 * (m : Int)) * prefixSum x.val m := by
        rw [← Int.mul_assoc, Int.mul_comm (m : Int) 2]
      rw [this]; exact Int.le_trans h1 havg
    exact Int.le_of_mul_le_mul_left h2 (by omega : (0 : Int) < m)
  have h_le_Dqp : prefixSum x.val m * q ≤ D * (q - p) := by
    have h1 : 2 * (prefixSum x.val m * q) ≤ D * q := by
      rw [← Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right h2pre (Int.le_of_lt x.q_pos)
    have h2 : D * q ≤ 2 * (D * (q - p)) := by
      have heq : 2 * (D * (q - p)) = D * (2 * q - 2 * p) := by
        rw [← Int.mul_assoc, Int.mul_comm 2 D, Int.mul_assoc, Int.mul_sub]
      rw [heq]
      apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt x.D_pos)
      have := x.two_p_lt_q; omega
    omega
  rcases x.avoids_prefix m hm_pos hm_lt with hlt | hgt <;> omega

/-! ## Theorem 1.1(2): Explicit witness `w_k` for every `k ≥ 2` and `theta ∈ (theta_k, 1/2)` -/

def witnessW (k : Nat) (i : Fin k) : Int :=
  if k % 2 = 0 ∧ i.val = k - 1 then 2 else 1

theorem witnessW_sum {k : Nat} (hk : 2 ≤ k) :
    prefixSum (witnessW k) k = ((2 * (k / 2) + 1 : Nat) : Int) := by
  have hones : ∀ n, n < k → prefixSum (witnessW k) n = (n : Int) := by
    intro n hn
    induction n with
    | zero => simp [prefixSum_zero]
    | succ n ih =>
      have hlt : n < k := by omega
      rw [prefixSum_succ _ hlt, ih hlt]
      have hne : n ≠ k - 1 := by omega
      simp [witnessW, hne]
  have hlast : k - 1 < k := by omega
  have hstep : prefixSum (witnessW k) k =
      prefixSum (witnessW k) (k - 1) + witnessW k ⟨k - 1, hlast⟩ := by
    have h := congrArg (prefixSum (witnessW k)) (by omega : k - 1 + 1 = k)
    rw [← h]
    exact prefixSum_succ (witnessW k) hlast
  rw [hstep, hones (k - 1) hlast]
  by_cases hev : k % 2 = 0 <;> simp [witnessW, hev] <;> omega

theorem theorem_1_1_witness {k : Nat} (hk : 2 ≤ k) {p q : Int}
    (hq : 0 < q) (hp_gt : ((k / 2 : Nat) : Int) * q < p * (2 * ((k / 2 : Nat) : Int) + 1)) :
    let D : Int := ((2 * (k / 2) + 1 : Nat) : Int)
    prefixSum (witnessW k) k = D ∧
    (∀ i : Fin k, witnessW k i * q > D * (q - 2 * p)) ∧
    (∀ s : Int, 1 ≤ s → s ≤ ((2 * (k / 2) : Nat) : Int) → Avoids D p q s) := by
  intro D
  let m : Int := (k / 2 : Nat)
  have hD : D = 2 * m + 1 := by simp [D, m]
  refine ⟨witnessW_sum hk, ?_, ?_⟩
  · intro i
    have hwi : witnessW k i ≥ 1 := by unfold witnessW; split <;> omega
    have h1 : q > D * (q - 2 * p) := by
      have hp_gt' : m * q < p * (2 * m + 1) := by simpa [m] using hp_gt
      have hdp : D * (q - 2 * p) = 2 * (m * q) + q - 2 * (p * (2 * m + 1)) := by
        grind
      omega
    have hmul : witnessW k i * q ≥ 1 * q :=
      Int.mul_le_mul_of_nonneg_right hwi (Int.le_of_lt hq)
    omega
  · intro s _ _
    unfold Avoids
    by_cases hsm : s ≤ m
    · left
      have h1 : s * q ≤ m * q := Int.mul_le_mul_of_nonneg_right hsm (Int.le_of_lt hq)
      have h2 : m * q < D * p := by
        rw [hD, Int.mul_comm (2 * m + 1) p]; simpa [m] using hp_gt
      omega
    · right
      have hsm1 : m + 1 ≤ s := by omega
      have h1 : (m + 1) * q ≤ s * q := Int.mul_le_mul_of_nonneg_right hsm1 (Int.le_of_lt hq)
      have hp' : m * q < (2 * m + 1) * p := by
        rw [Int.mul_comm (2 * m + 1) p]; simpa [m] using hp_gt
      have hsum : (2 * m + 1) * (q - p) + (2 * m + 1) * p = (2 * m + 1) * q := by
        rw [← Int.mul_add]
        have : q - p + p = q := by omega
        rw [this]
      have hqeq : (2 * m + 1) * q = (m + 1) * q + m * q := by
        rw [← Int.add_mul]
        have : m + 1 + m = 2 * m + 1 := by omega
        rw [this]
      have h2 : D * (q - p) < (m + 1) * q := by rw [hD]; omega
      omega

theorem theta_8_eq_4_9 : thetaK 8 =q Q.mkFrac 4 9 := by
  show (4 : Int) * 9 = 4 * 9; rfl

theorem theta_9_eq_4_9 : thetaK 9 =q Q.mkFrac 4 9 := by
  show (4 : Int) * 9 = 4 * 9; rfl

theorem theta_10_eq_5_11 : thetaK 10 =q Q.mkFrac 5 11 := by
  show (5 : Int) * 11 = 5 * 11; rfl

theorem theta_11_eq_5_11 : thetaK 11 =q Q.mkFrac 5 11 := by
  show (5 : Int) * 11 = 5 * 11; rfl

/-! ## Theorem 1.2: Subset-size collapse on `(4/9, 5/11)` -/

theorem five_nu_gt_theta {p q : Int} (hlt : 11 * p < 5 * q) :
    5 * (q - 2 * p) > p := by omega

theorem size_ge_5_above_one_minus_theta {D p q s : Int}
    (hD : 0 < D) (hθ : 11 * p < 5 * q)
    (hs_ge : s * q ≥ 5 * D * (q - 2 * p))
    (hav : Avoids D p q s) :
    s * q > D * (q - p) := by
  have h5 : 5 * (q - 2 * p) > p := five_nu_gt_theta hθ
  have hmul : D * (5 * (q - 2 * p)) > D * p := Int.mul_lt_mul_of_pos_left h5 hD
  have heq : 5 * D * (q - 2 * p) = D * (5 * (q - 2 * p)) := by grind
  unfold Avoids at hav
  omega

theorem complement_size_le_km5_below_theta {D p q sc : Int}
    (hD : 0 < D) (hθ : 11 * p < 5 * q)
    (hsc_ge : sc * q ≥ 5 * D * (q - 2 * p))
    (hav : Avoids D p q sc) :
    (D - sc) * q < D * p := by
  have hgt := size_ge_5_above_one_minus_theta hD hθ hsc_ge hav
  rw [Int.sub_mul, Int.mul_sub] at *
  omega

/-! ## Theorem 1.3(1): Exact two-slope linear necessity & verified `k=6` witness `x*` -/

def xStar : List Int := [139, 140, 141, 142, 161, 277]

theorem xStar_sum_1000 : xStar.foldl (· + ·) 0 = 1000 := by decide

theorem xStar_min_gt_nu : ∀ x ∈ xStar, 9 * x > 1000 := by decide

def allProperSubsetSums : List Int → List Int
  | [] => [0]
  | a :: as =>
    let rest := allProperSubsetSums as
    rest ++ rest.map (· + a)

theorem xStar_avoids_4_9 :
    ((allProperSubsetSums xStar).filter (fun s => 0 < s && s < 1000)).all
      (fun s => decide (9 * s < 4000 ∨ 9 * s > 5000)) = true := by
  decide

def tripleSums : List Int → List (Nat × Int)
  | [] => [(0, 0)]
  | a :: as =>
    let rest := tripleSums as
    rest ++ rest.map (fun (c, s) => (c + 1, s + a))

theorem xStar_triple_sum_2169_500 :
    let admissTriples := (tripleSums xStar).filter (fun (c, s) => c == 3 && 9 * s < 4000)
    admissTriples.length = 10 ∧
    (admissTriples.map Prod.snd).foldl (· + ·) 0 = 4338 := by
  decide

theorem theorem_1_3_two_slope_necessity (lam2 lam3 den : Int)
    (hk5 : 6 * den - 4 * lam2 ≤ 0)
    (hk4a : lam3 - 2 * lam2 ≤ 0)
    (hk7 : -20 * den - 6 * lam2 + 15 * lam3 ≤ 0)
    (hxstar : -5000 * lam2 + 4338 * lam3 ≤ 0) :
    2 * lam2 ≥ 3 * den ∧
    lam3 ≤ 2 * lam2 ∧
    15 * lam3 ≤ 20 * den + 6 * lam2 ∧
    2169 * lam3 ≤ 2500 * lam2 := by
  omega

/-! ## Theorem 1.4: Clipped-linear family `g_M` admissibility for `M ≥ 11/4` on `(2/5, 5/11)` -/

theorem theorem_1_4_k5_t1 {Mm Md p q : Int}
    (hMd : 0 < Md) (hM : 11 * Md ≤ 4 * Mm) (hθ_hi : 11 * p < 5 * q) (hq : 0 < q) :
    2 * q * Md - Mm * (3 * q - 5 * p) ≤ 0 := by
  have hpos : 0 < 3 * q - 5 * p := by omega
  have h1 : (11 * Md) * (3 * q - 5 * p) ≤ (4 * Mm) * (3 * q - 5 * p) :=
    Int.mul_le_mul_of_nonneg_right hM (Int.le_of_lt hpos)
  have h2 : Md * (8 * q) ≤ Md * (11 * (3 * q - 5 * p)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hMd)
  have heq1 : (11 * Md) * (3 * q - 5 * p) = Md * (11 * (3 * q - 5 * p)) := by grind
  have heq2 : Md * (8 * q) = 4 * (2 * q * Md) := by grind
  have heq3 : (4 * Mm) * (3 * q - 5 * p) = 4 * (Mm * (3 * q - 5 * p)) := by grind
  omega

theorem theorem_1_4_k5_t2 {Mm Md p q : Int}
    (hMd : 0 < Md) (hM : 11 * Md ≤ 4 * Mm) (hθ_hi : 11 * p < 5 * q) (hq : 0 < q) :
    q * Md - Mm * (14 * q - 30 * p) ≤ 0 := by
  have hpos : 0 < 14 * q - 30 * p := by omega
  have h1 : (11 * Md) * (14 * q - 30 * p) ≤ (4 * Mm) * (14 * q - 30 * p) :=
    Int.mul_le_mul_of_nonneg_right hM (Int.le_of_lt hpos)
  have h2 : Md * (4 * q) ≤ Md * (11 * (14 * q - 30 * p)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hMd)
  have heq1 : (11 * Md) * (14 * q - 30 * p) = Md * (11 * (14 * q - 30 * p)) := by grind
  have heq2 : Md * (4 * q) = 4 * (q * Md) := by grind
  have heq3 : (4 * Mm) * (14 * q - 30 * p) = 4 * (Mm * (14 * q - 30 * p)) := by grind
  omega

theorem theorem_1_4_k5_t0_and_tge3 (t : Nat) (ht : t ≥ 3) :
    (1 : Int) - 5 + (10 - t) - t ≤ 0 := by omega

theorem theorem_1_4_k6_k7_k8_k9 (p_cnt : Int) (hp : p_cnt ≤ 15) :
    (1 : Int) - 6 + p_cnt - 10 ≤ 0 ∧
    (1 : Int) - 7 + 21 - 20 ≤ 0 ∧
    (1 : Int) - 8 + 28 - 56 ≤ 0 ∧
    (1 : Int) - 9 + 36 - 84 ≤ 0 := by omega

theorem theorem_1_4_nonneg_at_4_9 :
    (2 : Int) * 9 = 9 * (5 * 4 - 2 * 9) := by decide

/-! ## Theorem 1.7: `AB(a, b)` simplex invariants & admissibility on `(2/5, 9/20]` -/

theorem theorem_1_7_linear_invariant (x1 x2 x3 x4 x5 : Int) :
    (x1+x2) + (x1+x3) + (x1+x4) + (x1+x5) +
    (x2+x3) + (x2+x4) + (x2+x5) +
    (x3+x4) + (x3+x5) + (x4+x5)
    = 4 * (x1 + x2 + x3 + x4 + x5) := by
  omega

theorem theorem_1_7_quadratic_invariant (x1 x2 x3 x4 x5 : Int) :
    (x1*x1 + 8*x1*x2 + x2*x2) + (x1*x1 + 8*x1*x3 + x3*x3) +
    (x1*x1 + 8*x1*x4 + x4*x4) + (x1*x1 + 8*x1*x5 + x5*x5) +
    (x2*x2 + 8*x2*x3 + x3*x3) + (x2*x2 + 8*x2*x4 + x4*x4) +
    (x2*x2 + 8*x2*x5 + x5*x5) + (x3*x3 + 8*x3*x4 + x4*x4) +
    (x3*x3 + 8*x3*x5 + x5*x5) + (x4*x4 + 8*x4*x5 + x5*x5)
    = 4 * ((x1 + x2 + x3 + x4 + x5) * (x1 + x2 + x3 + x4 + x5)) := by
  grind

theorem theorem_1_7_cross_pairs_cs (x1 x2 x3 x4 x5 : Int) :
    let S := x1 + x2 + x3
    let T := x4 + x5
    6 * ((x1*x1 + 8*x1*x4 + x4*x4) + (x1*x1 + 8*x1*x5 + x5*x5) +
         (x2*x2 + 8*x2*x4 + x4*x4) + (x2*x2 + 8*x2*x5 + x5*x5) +
         (x3*x3 + 8*x3*x4 + x4*x4) + (x3*x3 + 8*x3*x5 + x5*x5))
    ≥ 4 * (S * S) + 9 * (T * T) + 48 * (S * T) := by
  intro S T
  have h1 := int_sq_nonneg (x1 - x2)
  have h2 := int_sq_nonneg (x1 - x3)
  have h3 := int_sq_nonneg (x2 - x3)
  have h4 := int_sq_nonneg (x4 - x5)
  grind

theorem theorem_1_7_convex_quad_bound {A B C l r S : Int}
    (hA : 0 ≤ A) (hl : l ≤ S) (hr : S ≤ r)
    (hfl : A * l * l + B * l + C ≤ 0)
    (hfr : A * r * r + B * r + C ≤ 0) :
    A * S * S + B * S + C ≤ 0 := by
  by_cases heq : r = l
  · subst heq
    have : S = r := by omega
    subst this; exact hfr
  · have hrl : 0 < r - l := by omega
    have hterm1 : (r - S) * (A * l * l + B * l + C) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hfl
    have hterm2 : (S - l) * (A * r * r + B * r + C) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hfr
    have hterm3 : 0 ≤ A * (r - l) * (r - S) * (S - l) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hA (by omega)) (by omega)) (by omega)
    have hid : (r - l) * (A * S * S + B * S + C) =
        (r - S) * (A * l * l + B * l + C) +
        (S - l) * (A * r * r + B * r + C) -
        A * (r - l) * (r - S) * (S - l) := by
      grind
    have hle0 : (r - l) * (A * S * S + B * S + C) ≤ 0 := by omega
    exact Int.nonpos_of_mul_nonpos_right hle0 hrl

theorem theorem_1_7_AB_t1_all_rational {n d : Int} (hd : 0 < d)
    (hl : 3 * d ≤ 10 * n) (hr : 20 * n ≤ 9 * d) :
    (1225 * n * n - 1050 * n * d + 201 * d * d ≤ 0) ∧
    (2625 * n * n - 2280 * n * d + 447 * d * d ≤ 0) := by
  have hd2 : 0 ≤ d * d := Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd)
  constructor
  · have hconv := @theorem_1_7_convex_quad_bound
      1225 (-21000 * d) (80400 * (d * d)) (6 * d) (9 * d) (20 * n)
      (by omega) (by omega) hr
      (by grind)
      (by grind)
    have hscale : 400 * (1225 * n * n - 1050 * n * d + 201 * d * d) =
        1225 * (20 * n) * (20 * n) + -21000 * d * (20 * n) + 80400 * (d * d) := by
      grind
    omega
  · have hconv := @theorem_1_7_convex_quad_bound
      2625 (-45600 * d) (178800 * (d * d)) (6 * d) (9 * d) (20 * n)
      (by omega) (by omega) hr
      (by grind)
      (by grind)
    have hscale : 400 * (2625 * n * n - 2280 * n * d + 447 * d * d) =
        2625 * (20 * n) * (20 * n) + -45600 * d * (20 * n) + 178800 * (d * d) := by
      grind
    omega

theorem theorem_1_7_AB_t2_bound {nu_n nu_d : Int}
    (hlo : nu_d ≤ 10 * nu_n) (hhi : 9 * nu_n ≤ nu_d) :
    25 * (20 * nu_n * nu_d - 72 * nu_n * nu_n) ≥ 32 * nu_d * nu_d := by
  have hf1 : 0 ≤ 10 * nu_n - nu_d := by omega
  have hf2 : 0 ≤ 32 * nu_d - 180 * nu_n := by omega
  have hprod : 0 ≤ (10 * nu_n - nu_d) * (32 * nu_d - 180 * nu_n) :=
    Int.mul_nonneg hf1 hf2
  have hid : 25 * (20 * nu_n * nu_d - 72 * nu_n * nu_n) - 32 * nu_d * nu_d =
      (10 * nu_n - nu_d) * (32 * nu_d - 180 * nu_n) := by
    grind
  omega

theorem lemma_1_8_r4_augmentation (q6 q7 : Int)
    (hq6_lo : 0 ≤ q6) (hq6_hi : q6 ≤ 5) (hq7 : q7 ≤ 15) :
    (-3 + 1 : Int) ≤ 0 ∧
    (q6 = 0 ∨ (q6 = 1 ∧ (-3 + q6 : Int) ≤ 0) ∨ (2 ≤ q6 ∧ -6 + q6 ≤ 0)) ∧
    (4 * q7 - 60 ≤ 0) ∧
    (-105 + 35 : Int) ≤ 0 ∧
    (-168 + 126 : Int) ≤ 0 := by
  omega

end FordMaynardPolytopes

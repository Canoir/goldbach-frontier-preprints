/-!
Machine-Verified Core Theorems of Paper 4:
  "Rectangular Exterior-Power Cartier Rank Collapse, Universal Nilpotency,
   and Global Zero Unit-Root Slopes for F_{p^r}[T^p]-Cosets"

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Pure Lean 4 (Init-only, zero external dependencies, zero sorry, zero custom axioms).
Formalizes over an arbitrary commutative field K:
  1. Lemma 2.1 (`im_deriv_iff_cartier_zero`, `cartier_shift_pow`):
     Characterization of im(d/dY) and Frobenius p-power shift equivariance.
  2. Theorem 1.1(2) (`rect_kernel_deg_le`, `rect_kernel_mem`, `cartierMat_eq_cartier_polyMul`,
     `strict_deg_lin_indep`, `pigeonhole_lin_dep`, `rank_collapse_image_dep`,
     `theorem_1_1_rank_collapse`):
     Explicit (k1 + 1)-dimensional kernel {Y^(p*a) R_S(Y) : 0 <= a <= k1} inside
     V_{d - 1 + k2}, exact matrix-polynomial identification C_{d+k1, d+k2}^{(p)}(Q_S),
     universal field-general rank collapse <= d - 2 - (k1 - k2) <= d - 2, and
     annihilation of every (d - 1)-tuple in the image (Lambda^{d-1} C = 0).
  3. Theorem 1.5(1) (`theorem_1_5_boundary_rank_collapse`):
     Sharp boundary M = p * d strictly sub-diagonal (k1 > k2) rank collapse <= d - 2.
  4. Theorem 1.2 (`theorem_1_2_nilpotency`, `theorem_1_2_semilinear_vanishing`):
     Strict block upper-triangularity and universal nilpotency (Psi^(L+1) = 0)
     and semilinear collapse (Psi^r = 0 for r > L).
-/

namespace CartierCollapse

-- ============================================================================
-- 1. Abstract Commutative Ring & Field (Zero Mathlib Dependency)
-- ============================================================================

class CommRing (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_zero : ∀ a : K, add a zero = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  add_comm : ∀ a b : K, add a b = add b a
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_one : ∀ a : K, mul a one = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)

class CommField (K : Type) extends CommRing K where
  inv : K → K
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ {a : K}, a ≠ zero → mul a (inv a) = one

section RingFieldLemmas

variable {K : Type} [CommRing K]

@[inline] def z (K : Type) [CommRing K] : K := CommRing.zero
@[inline] def u (K : Type) [CommRing K] : K := CommRing.one
@[inline] def radd (a b : K) : K := CommRing.add a b
@[inline] def rneg (a : K) : K := CommRing.neg a
@[inline] def rsub (a b : K) : K := radd a (rneg b)
@[inline] def rmul (a b : K) : K := CommRing.mul a b

infixl:65 " +ᵣ " => radd
infixl:65 " -ᵣ " => rsub
prefix:100 "-ᵣ" => rneg
infixl:70 " *ᵣ " => rmul

theorem rsub_def (a b : K) : a -ᵣ b = a +ᵣ (-ᵣb) := rfl
theorem radd_assoc (a b c : K) : (a +ᵣ b) +ᵣ c = a +ᵣ (b +ᵣ c) := CommRing.add_assoc a b c
theorem zero_radd (a : K) : z K +ᵣ a = a := CommRing.zero_add a
theorem radd_zero (a : K) : a +ᵣ z K = a := CommRing.add_zero a
theorem radd_left_neg (a : K) : (-ᵣa) +ᵣ a = z K := CommRing.add_left_neg a
theorem radd_comm (a b : K) : a +ᵣ b = b +ᵣ a := CommRing.add_comm a b
theorem rmul_assoc (a b c : K) : (a *ᵣ b) *ᵣ c = a *ᵣ (b *ᵣ c) := CommRing.mul_assoc a b c
theorem one_rmul (a : K) : u K *ᵣ a = a := CommRing.one_mul a
theorem rmul_one (a : K) : a *ᵣ u K = a := CommRing.mul_one a
theorem rmul_comm (a b : K) : a *ᵣ b = b *ᵣ a := CommRing.mul_comm a b
theorem left_rdistrib (a b c : K) : a *ᵣ (b +ᵣ c) = (a *ᵣ b) +ᵣ (a *ᵣ c) :=
  CommRing.left_distrib a b c

theorem right_rdistrib (a b c : K) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [rmul_comm, left_rdistrib, rmul_comm c a, rmul_comm c b]

theorem radd_right_neg (a : K) : a +ᵣ (-ᵣa) = z K := by
  rw [radd_comm, radd_left_neg]

theorem rsub_self (a : K) : a -ᵣ a = z K := radd_right_neg a

theorem radd_left_cancel {a b c : K} (h : a +ᵣ b = a +ᵣ c) : b = c := by
  have h1 : (-ᵣa) +ᵣ (a +ᵣ b) = (-ᵣa) +ᵣ (a +ᵣ c) := congrArg (radd (-ᵣa)) h
  rw [← radd_assoc, ← radd_assoc, radd_left_neg, zero_radd, zero_radd] at h1
  exact h1

theorem rmul_zero (a : K) : a *ᵣ z K = z K := by
  have h : (a *ᵣ z K) +ᵣ (a *ᵣ z K) = (a *ᵣ z K) +ᵣ z K := by
    rw [← left_rdistrib, zero_radd, radd_zero]
  exact radd_left_cancel h

theorem zero_rmul (a : K) : z K *ᵣ a = z K := by
  rw [rmul_comm, rmul_zero]

theorem rmul_rneg (a b : K) : a *ᵣ (-ᵣb) = -ᵣ(a *ᵣ b) := by
  have h : (a *ᵣ b) +ᵣ (a *ᵣ (-ᵣb)) = (a *ᵣ b) +ᵣ (-ᵣ(a *ᵣ b)) := by
    rw [← left_rdistrib, radd_right_neg, rmul_zero, radd_right_neg]
  exact radd_left_cancel h

theorem rneg_rmul (a b : K) : (-ᵣa) *ᵣ b = -ᵣ(a *ᵣ b) := by
  rw [rmul_comm, rmul_rneg, rmul_comm]

theorem rneg_zero : -ᵣ(z K) = z K := by
  have h : z K +ᵣ (-ᵣ(z K)) = z K := radd_right_neg (z K)
  rw [zero_radd] at h
  exact h

theorem radd_swap_mid (a b c d : K) :
    (a +ᵣ b) +ᵣ (c +ᵣ d) = (a +ᵣ c) +ᵣ (b +ᵣ d) := by
  rw [radd_assoc, ← radd_assoc b c d, radd_comm b c, radd_assoc c b d, ← radd_assoc]

theorem rsub_eq_zero_iff (a b : K) : a -ᵣ b = z K ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x +ᵣ b) h
    rw [rsub_def, radd_assoc, radd_left_neg, radd_zero, zero_radd] at h1
    exact h1
  · intro h
    rw [h, rsub_self]

theorem rneg_radd (a b : K) : -ᵣ(a +ᵣ b) = (-ᵣa) +ᵣ (-ᵣb) := by
  have hh : (a +ᵣ b) +ᵣ ((-ᵣa) +ᵣ (-ᵣb)) = z K := by
    rw [radd_swap_mid, radd_right_neg, radd_right_neg, radd_zero]
  have h2 := congrArg (fun x => (-ᵣ(a +ᵣ b)) +ᵣ x) hh
  rw [← radd_assoc, radd_left_neg, zero_radd, radd_zero] at h2
  exact h2.symm

end RingFieldLemmas

section FieldOnlyLemmas

variable {K : Type} [CommField K]

theorem rmul_inv_cancel {a : K} (ha : a ≠ z K) : a *ᵣ CommField.inv a = u K :=
  CommField.mul_inv_cancel ha

theorem inv_rmul_cancel {a : K} (ha : a ≠ z K) : CommField.inv a *ᵣ a = u K := by
  rw [rmul_comm, rmul_inv_cancel ha]

theorem eq_zero_of_rmul_eq_zero {a b : K} (h : a *ᵣ b = z K) (ha : a ≠ z K) : b = z K := by
  have h1 : (CommField.inv a *ᵣ a) *ᵣ b = CommField.inv a *ᵣ z K := by
    rw [rmul_assoc, h]
  rw [inv_rmul_cancel ha, one_rmul, rmul_zero] at h1
  exact h1

theorem rone_ne_zero : u K ≠ z K := CommField.one_ne_zero

end FieldOnlyLemmas

-- ============================================================================
-- 2. Finite Sums over Nat
-- ============================================================================

section FinSum

variable {K : Type} [CommRing K]

def finSum : Nat → (Nat → K) → K
  | 0, _ => z K
  | n + 1, g => finSum n g +ᵣ g n

theorem finSum_zero (g : Nat → K) : finSum 0 g = z K := rfl
theorem finSum_succ (n : Nat) (g : Nat → K) : finSum (n + 1) g = finSum n g +ᵣ g n := rfl

theorem finSum_congr {n : Nat} {f g : Nat → K} (h : ∀ j, j < n → f j = g j) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k))),
        h k (Nat.lt_succ_self k)]

theorem finSum_eq_zero {n : Nat} {g : Nat → K} (h : ∀ j, j < n → g j = z K) :
    finSum n g = z K := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k))),
        h k (Nat.lt_succ_self k), radd_zero]

theorem finSum_add (n : Nat) (f g : Nat → K) :
    finSum n (fun j => f j +ᵣ g j) = finSum n f +ᵣ finSum n g := by
  induction n with
  | zero => simp [finSum, zero_radd]
  | succ k ih =>
    simp only [finSum]
    rw [ih, radd_swap_mid]

theorem finSum_sub (n : Nat) (f g : Nat → K) :
    finSum n (fun j => f j -ᵣ g j) = finSum n f -ᵣ finSum n g := by
  induction n with
  | zero =>
    rw [finSum_zero, finSum_zero, finSum_zero, rsub_self]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih, rsub_def, rsub_def, rsub_def,
        rneg_radd, radd_swap_mid]

theorem finSum_rmul_left (n : Nat) (c : K) (g : Nat → K) :
    finSum n (fun j => c *ᵣ g j) = c *ᵣ finSum n g := by
  induction n with
  | zero => simp [finSum, rmul_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih, left_rdistrib]

theorem finSum_rmul_right (n : Nat) (g : Nat → K) (c : K) :
    finSum n (fun j => g j *ᵣ c) = finSum n g *ᵣ c := by
  induction n with
  | zero => simp [finSum, zero_rmul]
  | succ k ih =>
    simp only [finSum]
    rw [ih, right_rdistrib]

theorem finSum_comm (n m : Nat) (f : Nat → Nat → K) :
    finSum n (fun i => finSum m (fun j => f i j)) =
      finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (finSum_eq_zero (fun _ _ => rfl)).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih, finSum_add]

theorem finSum_trunc {n m : Nat} (hle : m ≤ n) {g : Nat → K}
    (hzero : ∀ j, m ≤ j → j < n → g j = z K) :
    finSum n g = finSum m g := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hle
    subst hm; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hk : m ≤ k := Nat.le_of_lt_succ hlt
      simp only [finSum]
      rw [ih hk (fun j hmj hjk => hzero j hmj (Nat.lt_trans hjk (Nat.lt_succ_self k))),
          hzero k hk (Nat.lt_succ_self k), radd_zero]

theorem finSum_succ_shift (n : Nat) (g : Nat → K) :
    finSum (n + 1) g = g 0 +ᵣ finSum n (fun r => g (r + 1)) := by
  induction n with
  | zero =>
    rw [finSum_succ, finSum_zero, finSum_zero, zero_radd, radd_zero]
  | succ k ih =>
    rw [finSum_succ, ih, radd_assoc, ← finSum_succ]

theorem finSum_rev (n : Nat) (g : Nat → K) :
    finSum n (fun r => g (n - 1 - r)) = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ_shift]
    have h0 : (k + 1 - 1 - 0) = k := by omega
    rw [h0]
    have htail : finSum k (fun r => g (k + 1 - 1 - (r + 1))) = finSum k (fun r => g (k - 1 - r)) := by
      apply finSum_congr
      intro r _
      have : k + 1 - 1 - (r + 1) = k - 1 - r := by omega
      rw [this]
    rw [htail, ih, radd_comm, finSum_succ]

def skipIdx (j0 k : Nat) : Nat :=
  if k < j0 then k else k + 1

theorem skipIdx_lt {n j0 k : Nat} (hk : k < n) : skipIdx j0 k < n + 1 := by
  simp only [skipIdx]
  split <;> omega

theorem finSum_skip (n j0 : Nat) (hj0 : j0 < n + 1) (g : Nat → K) :
    finSum (n + 1) g = g j0 +ᵣ finSum n (fun k => g (skipIdx j0 k)) := by
  induction n generalizing j0 with
  | zero =>
    have hj : j0 = 0 := by omega
    subst hj
    simp only [finSum, zero_radd, radd_zero]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj0) with rfl | hlt
    · rw [finSum_succ, radd_comm (finSum (m + 1) g) (g (m + 1))]
      congr 1
      apply finSum_congr
      intro k hk
      simp only [skipIdx]
      split
      · rfl
      · omega
    · have ih_inst := ih j0 hlt
      rw [finSum_succ, ih_inst, radd_assoc]
      congr 1
      rw [finSum_succ]
      congr 1
      simp only [skipIdx]
      split
      · omega
      · rfl

end FinSum

-- ============================================================================
-- 3. Polynomials, p-Cartier Contraction, and Anderson-Style Algebraic Lemmas
-- ============================================================================

section Polynomials

variable {K : Type} [CommRing K]

abbrev Poly (K : Type) := Nat → K

def DegLe (f : Poly K) (m : Nat) : Prop :=
  ∀ j, m < j → f j = z K

def polyMul (f g : Poly K) (k : Nat) : K :=
  finSum (k + 1) (fun j => f j *ᵣ g (k - j))

def shiftMul (s : Nat) (f : Poly K) (k : Nat) : K :=
  if s ≤ k then f (k - s) else z K

def cartier (p : Nat) (f : Poly K) (i : Nat) : K :=
  f (p * i + p - 1)

theorem degLe_mono {f : Poly K} {m1 m2 : Nat} (hle : m1 ≤ m2) (h : DegLe f m1) :
    DegLe f m2 :=
  fun j hj => h j (Nat.lt_of_le_of_lt hle hj)

theorem degLe_shiftMul {f : Poly K} {s m : Nat} (hf : DegLe f m) :
    DegLe (shiftMul s f) (s + m) := by
  intro j hj
  simp only [shiftMul]
  split
  · exact hf (j - s) (by omega)
  · rfl

/-- Lemma 2.1: Membership Q in im(d/dY) is equivalent to Cartier contraction vanishing. -/
theorem im_deriv_iff_cartier_zero (p : Nat) (Q : Poly K) :
    (∀ t : Nat, Q (p * t + p - 1) = z K) ↔ cartier p Q = (fun _ => z K) := by
  constructor
  · intro h
    funext i
    exact h i
  · intro h t
    exact congrFun h t

/-- Frobenius p-power shift equivariance:
    Lambda_p(Y^(p*a) * Q(Y)) = Y^a * Lambda_p(Q(Y)). -/
theorem cartier_shift_pow {p : Nat} (hp : 1 ≤ p) (a : Nat) (Q : Poly K) :
    cartier p (shiftMul (p * a) Q) = shiftMul a (cartier p Q) := by
  funext i
  simp only [cartier, shiftMul]
  by_cases ha : a ≤ i
  · have hpi_pa : p * a ≤ p * i := Nat.mul_le_mul_left p ha
    have hpa : p * a ≤ p * i + p - 1 := by omega
    have hdiff : p * i + p - 1 - p * a = p * (i - a) + p - 1 := by
      have hsub : p * i - p * a = p * (i - a) := (Nat.mul_sub_left_distrib p i a).symm
      omega
    have h1 : (if p * a ≤ p * i + p - 1 then Q (p * i + p - 1 - p * a) else z K) =
        Q (p * i + p - 1 - p * a) := by simp [hpa]
    have h2 : (if a ≤ i then Q (p * (i - a) + p - 1) else z K) =
        Q (p * (i - a) + p - 1) := by simp [ha]
    rw [h1, h2, hdiff]
  · have hlt : i + 1 ≤ a := Nat.lt_of_not_ge ha
    have hpa_gt : p * i + p - 1 < p * a := by
      have h1 : p * (i + 1) ≤ p * a := Nat.mul_le_mul_left p hlt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    have hnot1 : ¬ (p * a ≤ p * i + p - 1) := Nat.not_le_of_gt hpa_gt
    have h1 : (if p * a ≤ p * i + p - 1 then Q (p * i + p - 1 - p * a) else z K) = z K := by
      simp [hnot1]
    have h2 : (if a ≤ i then Q (p * (i - a) + p - 1) else z K) = z K := by simp [ha]
    rw [h1, h2]

/-- Polynomial multiplication distributes over monomial shift Y^s. -/
theorem polyMul_shiftMul (Q R : Poly K) (s : Nat) :
    polyMul Q (shiftMul s R) = shiftMul s (polyMul Q R) := by
  funext k
  simp only [polyMul, shiftMul]
  by_cases hs : s ≤ k
  · split
    · have hm_le : (k - s) + 1 ≤ k + 1 := by omega
      have htrunc :
          finSum (k + 1) (fun j => Q j *ᵣ (if s ≤ k - j then R (k - j - s) else z K))
          = finSum ((k - s) + 1) (fun j => Q j *ᵣ (if s ≤ k - j then R (k - j - s) else z K)) := by
        apply finSum_trunc hm_le
        intro j hmj _
        split
        · omega
        · rw [rmul_zero]
      rw [htrunc]
      apply finSum_congr
      intro j hj
      split
      · have hdiff : k - j - s = (k - s) - j := by omega
        rw [hdiff]
      · omega
    · contradiction
  · split
    · contradiction
    · apply finSum_eq_zero
      intro j _
      split
      · omega
      · rw [rmul_zero]

end Polynomials

-- ============================================================================
-- 4. Rectangular Cartier Matrix and Matrix-Polynomial Identification
-- ============================================================================

section MatrixIdentification

variable {K : Type} [CommRing K]

def cartierMat (p : Nat) (Q : Poly K) (i j : Nat) : K :=
  if j ≤ p * i + p - 1 then Q (p * i + p - 1 - j) else z K

def matVec (M : Nat → Nat → K) (L2 : Nat) (f : Poly K) (i : Nat) : K :=
  finSum L2 (fun j => M i j *ᵣ f j)

/-- Exact entry-wise equality between the rectangular Cartier matrix
    applied to f in V_{L2} and the polynomial Cartier operator Lambda_p(Q * f). -/
theorem cartierMat_eq_cartier_polyMul
    {p L2 : Nat} (Q f : Poly K) (hf : ∀ j, L2 ≤ j → f j = z K) (i : Nat) :
    matVec (cartierMat p Q) L2 f i = cartier p (polyMul Q f) i := by
  let N0 := p * i + p - 1
  simp only [matVec, cartier, polyMul]
  let B := max L2 (N0 + 1)
  have h1 : finSum L2 (fun j => cartierMat p Q i j *ᵣ f j) =
      finSum B (fun j => cartierMat p Q i j *ᵣ f j) := by
    apply Eq.symm
    apply finSum_trunc (Nat.le_max_left L2 (N0 + 1))
    intro j hj _
    rw [hf j hj, rmul_zero]
  have h2 : finSum (N0 + 1) (fun j => cartierMat p Q i j *ᵣ f j) =
      finSum B (fun j => cartierMat p Q i j *ᵣ f j) := by
    apply Eq.symm
    apply finSum_trunc (Nat.le_max_right L2 (N0 + 1))
    intro j hj _
    have hnot : ¬ (j ≤ N0) := by omega
    simp only [cartierMat]
    split
    · omega
    · rw [zero_rmul]
  rw [h1, ← h2]
  have h3 : finSum (N0 + 1) (fun j => cartierMat p Q i j *ᵣ f j) =
      finSum (N0 + 1) (fun j => Q (N0 - j) *ᵣ f j) := by
    apply finSum_congr
    intro j hj
    simp only [cartierMat]
    split
    · rfl
    · omega
  rw [h3]
  have hrev := finSum_rev (N0 + 1) (fun r => Q r *ᵣ f (N0 - r))
  have hrew : finSum (N0 + 1) (fun r => Q (N0 + 1 - 1 - r) *ᵣ f (N0 - (N0 + 1 - 1 - r))) =
      finSum (N0 + 1) (fun j => Q (N0 - j) *ᵣ f j) := by
    apply finSum_congr
    intro j _
    have hsub1 : N0 + 1 - 1 - j = N0 - j := by omega
    have hsub2 : N0 - (N0 - j) = j := by omega
    rw [hsub1, hsub2]
  rw [← hrew]
  exact hrev

/-- Linearity of matVec over finite linear combinations of domain polynomials. -/
theorem matVec_linComb (M : Nat → Nat → K) (L2 r : Nat)
    (c : Nat → K) (v : Nat → Poly K) (i : Nat) :
    finSum r (fun a => c a *ᵣ matVec M L2 (v a) i) =
      matVec M L2 (fun j => finSum r (fun a => c a *ᵣ v a j)) i := by
  simp only [matVec]
  calc
    finSum r (fun a => c a *ᵣ finSum L2 (fun j => M i j *ᵣ v a j))
      = finSum r (fun a => finSum L2 (fun j => c a *ᵣ (M i j *ᵣ v a j))) := by
          apply finSum_congr
          intro a _
          exact (finSum_rmul_left L2 (c a) _).symm
    _ = finSum L2 (fun j => finSum r (fun a => c a *ᵣ (M i j *ᵣ v a j))) :=
          finSum_comm r L2 _
    _ = finSum L2 (fun j => M i j *ᵣ finSum r (fun a => c a *ᵣ v a j)) := by
          apply finSum_congr
          intro j _
          rw [← finSum_rmul_left r (M i j)]
          apply finSum_congr
          intro a _
          rw [← rmul_assoc, rmul_comm (c a) (M i j), rmul_assoc]

end MatrixIdentification

-- ============================================================================
-- 5. Kernel Membership, Degree Cancellation, and Linear Independence
-- ============================================================================

section KernelAndIndependence

variable {K : Type} [CommField K]

def LinIndepOn (K : Type) [CommField K] (r n : Nat) (v : Nat → Nat → K) : Prop :=
  ∀ c : Nat → K,
    (∀ i, i < n → finSum r (fun a => c a *ᵣ v a i) = z K) →
    ∀ a, a < r → c a = z K

theorem mul_pred_add_self (p d : Nat) (hp : 1 ≤ p) : (p - 1) * d + d = p * d := by
  rw [← Nat.succ_mul, Nat.succ_eq_add_one]
  have h1 : p - 1 + 1 = p := by omega
  rw [h1]

/-- Exact degree cancellation in Theorem 1.1(2):
    For M <= p * d - 2, k1 >= k2 >= 0, N = p*k1 + (p-1)*d - k2 <= M,
    and deg R_S <= M - N, every v_a = Y^(p*a) R_S(Y) (0 <= a <= k1)
    satisfies deg(v_a) <= d - 2 + k2, so v_a in V_{d - 1 + k2}. -/
theorem rect_kernel_deg_le
    {p d M k1 k2 N a : Nat}
    (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hM : M ≤ p * d - 2)
    (hk : k2 ≤ k1) (ha : a ≤ k1)
    (hN_def : N = p * k1 + (p - 1) * d - k2)
    (hN_le : N ≤ M)
    {R_S : Poly K} (hR : DegLe R_S (M - N)) :
    DegLe (shiftMul (p * a) R_S) (d - 2 + k2) := by
  apply degLe_mono _ (degLe_shiftMul (s := p * a) hR)
  have hk_bound : k2 ≤ p * k1 := Nat.le_trans hk (Nat.le_mul_of_pos_left k1 (by omega))
  have h1 : p * a + (M - N) ≤ p * k1 + (M - N) := by
    have : p * a ≤ p * k1 := Nat.mul_le_mul_left p ha
    omega
  have hpd := mul_pred_add_self p d (by omega)
  have h2 : p * k1 + (M - N) ≤ d - 2 + k2 := by
    rw [hN_def]
    omega
  exact Nat.le_trans h1 h2

/-- Kernel annihilation in Theorem 1.1(2) and Theorem 1.5(1):
    Whenever Q = Q_S * R_S with cartier p Q = 0, every v_a = Y^(p*a) R_S
    with deg(v_a) <= L2 - 1 lies in ker(cartierMat p Q_S : V_{L2} -> V_{L1}). -/
theorem rect_kernel_mem
    {p L2 a : Nat} (hp : 1 ≤ p)
    {Q Q_S R_S : Poly K}
    (hQ_deriv : ∀ t : Nat, Q (p * t + p - 1) = z K)
    (hfact : polyMul Q_S R_S = Q)
    (hv_deg : DegLe (shiftMul (p * a) R_S) (L2 - 1)) (hL2 : 1 ≤ L2)
    (i : Nat) :
    matVec (cartierMat p Q_S) L2 (shiftMul (p * a) R_S) i = z K := by
  have hzero_tail : ∀ j, L2 ≤ j → shiftMul (p * a) R_S j = z K := by
    intro j hj
    exact hv_deg j (by omega)
  rw [cartierMat_eq_cartier_polyMul Q_S (shiftMul (p * a) R_S) hzero_tail i]
  rw [polyMul_shiftMul Q_S R_S (p * a), hfact, cartier_shift_pow hp a Q]
  have hcart : cartier p Q = (fun _ => z K) := (im_deriv_iff_cartier_zero p Q).mp hQ_deriv
  rw [hcart]
  simp only [shiftMul]
  split <;> rfl

/-- Strict degree separation implies linear independence of {Y^(p*a) R_S : a < r}
    inside V_{n}, whenever R_S has exact leading degree m (R_S m != 0 and DegLe R_S m)
    and all leading degrees p*a + m < n. -/
theorem strict_deg_lin_indep
    {p m : Nat} (hp : 1 ≤ p)
    {R_S : Poly K} (hR_le : DegLe R_S m) (hR_lead : R_S m ≠ z K) :
    ∀ (r n : Nat),
      (∀ a, a < r → p * a + m < n) →
      LinIndepOn K r n (fun a => shiftMul (p * a) R_S) := by
  intro r
  induction r with
  | zero =>
    intro n _ c _ a ha
    contradiction
  | succ r' ih =>
    intro n hbound c hsum
    have hidx_lt : p * r' + m < n := hbound r' (Nat.lt_succ_self r')
    have htop := hsum (p * r' + m) hidx_lt
    simp only [finSum] at htop
    have hlower : finSum r' (fun a => c a *ᵣ shiftMul (p * a) R_S (p * r' + m)) = z K := by
      apply finSum_eq_zero
      intro a ha
      have hgt : p * a + m < p * r' + m := by
        have h1 : p * (a + 1) ≤ p * r' := Nat.mul_le_mul_left p ha
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      have hva0 : shiftMul (p * a) R_S (p * r' + m) = z K :=
        degLe_shiftMul hR_le (p * r' + m) hgt
      rw [hva0, rmul_zero]
    rw [hlower, zero_radd] at htop
    have hv_lead : shiftMul (p * r') R_S (p * r' + m) = R_S m := by
      simp only [shiftMul]
      split
      · have hsub : p * r' + m - p * r' = m := by omega
        rw [hsub]
      · omega
    rw [hv_lead] at htop
    have hcr' : c r' = z K := by
      rw [rmul_comm] at htop
      exact eq_zero_of_rmul_eq_zero htop hR_lead
    have hsum' : ∀ i, i < n → finSum r' (fun a => c a *ᵣ shiftMul (p * a) R_S i) = z K := by
      intro i hi
      have hsi := hsum i hi
      simp only [finSum] at hsi
      rw [hcr', zero_rmul, radd_zero] at hsi
      exact hsi
    have hprev := ih n (fun a ha => hbound a (Nat.lt_trans ha (Nat.lt_succ_self r'))) c hsum'
    intro a ha
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | hlt
    · exact hcr'
    · exact hprev a hlt

end KernelAndIndependence

-- ============================================================================
-- 6. Field-General Rank Collapse, Theorem 1.1(2), and Theorem 1.5(1)
-- ============================================================================

section RankCollapse

variable {K : Type} [CommField K]

/-- Pigeonhole linear dependence: Any (n + 1) vectors in K^n are linearly dependent. -/
theorem pigeonhole_lin_dep :
    ∀ (n : Nat) (w : Nat → Nat → K),
      ∃ c : Nat → K,
        (∃ j, j < n + 1 ∧ c j ≠ z K) ∧
        ∀ i, i < n → finSum (n + 1) (fun j => c j *ᵣ w j i) = z K := by
  intro n
  induction n with
  | zero =>
    intro w
    refine ⟨fun _ => u K, ⟨0, Nat.zero_lt_one, rone_ne_zero⟩, ?_⟩
    intro i hi
    contradiction
  | succ m ih =>
    intro w
    by_cases hex : ∃ j0, j0 < m + 2 ∧ w j0 m ≠ z K
    · rcases hex with ⟨j0, hj0, hw0⟩
      let invW : K := CommField.inv (w j0 m)
      let s : Nat → K := fun k => w (skipIdx j0 k) m *ᵣ invW
      let uvec : Nat → Nat → K := fun k i => w (skipIdx j0 k) i -ᵣ (s k *ᵣ w j0 i)
      rcases ih uvec with ⟨d, ⟨k0, hk0, hd0⟩, hudep⟩
      have hu_last : ∀ k, uvec k m = z K := by
        intro k
        dsimp only [uvec, s]
        rw [rmul_assoc, inv_rmul_cancel hw0, rmul_one, rsub_self]
      have hudep_all : ∀ i, i < m + 1 → finSum (m + 1) (fun k => d k *ᵣ uvec k i) = z K := by
        intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
        · apply finSum_eq_zero
          intro k _
          rw [hu_last k, rmul_zero]
        · exact hudep i hlt
      let c0 : K := -ᵣ(finSum (m + 1) (fun k => d k *ᵣ s k))
      let c : Nat → K := fun j =>
        if j = j0 then c0
        else if j < j0 then d j
        else d (j - 1)
      have hc_skip : ∀ k, c (skipIdx j0 k) = d k := by
        intro k
        dsimp only [c, skipIdx]
        by_cases hkj : k < j0
        · have hne : k ≠ j0 := Nat.ne_of_lt hkj
          simp [hkj, hne]
        · have hne : k + 1 ≠ j0 := by omega
          have hnot_lt : ¬ (k + 1 < j0) := by omega
          have hsub : k + 1 - 1 = k := by omega
          simp [hkj, hne, hnot_lt, hsub]
      refine ⟨c, ⟨skipIdx j0 k0, skipIdx_lt hk0, ?_⟩, ?_⟩
      · rw [hc_skip k0]
        exact hd0
      · intro i hi
        rw [finSum_skip (m + 1) j0 hj0 (fun j => c j *ᵣ w j i)]
        have hcj0 : c j0 = c0 := by
          dsimp only [c]
          split
          · rfl
          · contradiction
        rw [hcj0]
        have hcongr :
            finSum (m + 1) (fun k => c (skipIdx j0 k) *ᵣ w (skipIdx j0 k) i) =
            finSum (m + 1) (fun k => d k *ᵣ w (skipIdx j0 k) i) := by
          apply finSum_congr
          intro k _
          rw [hc_skip k]
        rw [hcongr]
        dsimp only [c0]
        rw [rneg_rmul, ← finSum_rmul_right (m + 1) (fun k => d k *ᵣ s k) (w j0 i)]
        rw [radd_comm, ← rsub_def]
        have hmatch :
            finSum (m + 1) (fun k => d k *ᵣ w (skipIdx j0 k) i) -ᵣ
              finSum (m + 1) (fun k => (d k *ᵣ s k) *ᵣ w j0 i) =
            finSum (m + 1) (fun k => d k *ᵣ uvec k i) := by
          rw [← finSum_sub (m + 1)]
          apply finSum_congr
          intro k _
          dsimp only [uvec]
          rw [rsub_def, rsub_def, left_rdistrib, rmul_rneg, rmul_assoc]
        rw [hmatch]
        exact hudep_all i hi
    · have hw_zero : ∀ j, j < m + 2 → w j m = z K := by
        intro j hj
        exact Classical.byContradiction (fun hnz => hex ⟨j, hj, hnz⟩)
      rcases ih w with ⟨d, ⟨j0, hj0, hd0⟩, hwdep⟩
      let c : Nat → K := fun j => if j < m + 1 then d j else z K
      refine ⟨c, ⟨j0, Nat.lt_trans hj0 (Nat.lt_succ_self (m + 1)), ?_⟩, ?_⟩
      · dsimp only [c]
        split
        · exact hd0
        · contradiction
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
        · apply finSum_eq_zero
          intro j hj
          rw [hw_zero j hj, rmul_zero]
        · rw [finSum_succ]
          have hlast : c (m + 1) = z K := by
            dsimp only [c]
            split
            · omega
            · rfl
          rw [hlast, zero_rmul, radd_zero]
          have hcongr :
              finSum (m + 1) (fun j => c j *ᵣ w j i) =
              finSum (m + 1) (fun j => d j *ᵣ w j i) := by
            apply finSum_congr
            intro j hj
            dsimp only [c]
            split
            · rfl
            · contradiction
          rw [hcongr]
          exact hwdep i hlt

/-- General Rank Collapse Theorem over any field K:
    If a linear matrix map M : K^n -> K^m annihilates r linearly independent
    vectors v_0,...,v_{r-1} in K^n (with r <= n), then EVERY (n - r + 1)-tuple
    of image vectors M(u_0),...,M(u_{n-r}) is linearly dependent (rank M <= n - r). -/
theorem rank_collapse_image_dep
    {r n m : Nat} (hr : r ≤ n)
    (M : Nat → Nat → K)
    (v : Nat → Poly K)
    (hv_indep : LinIndepOn K r n v)
    (hv_ker : ∀ a, a < r → ∀ i, i < m → matVec M n (v a) i = z K)
    (uvec : Nat → Poly K) :
    ∃ b : Nat → K,
      (∃ l, l < n - r + 1 ∧ b l ≠ z K) ∧
      ∀ i, i < m → finSum (n - r + 1) (fun l => b l *ᵣ matVec M n (uvec l) i) = z K := by
  have hsum_rs : r + (n - r + 1) = n + 1 := by omega
  let w : Nat → Poly K := fun idx => if idx < r then v idx else uvec (idx - r)
  rcases pigeonhole_lin_dep n w with ⟨c, ⟨j_nz, _, hcj_nz⟩, hw_dep⟩
  have hsplit : ∀ i, finSum (n + 1) (fun idx => c idx *ᵣ w idx i) =
      finSum r (fun a => c a *ᵣ v a i) +ᵣ finSum (n - r + 1) (fun l => c (r + l) *ᵣ uvec l i) := by
    intro i
    have hsplit_len : ∀ t : Nat,
        finSum (r + t) (fun idx => c idx *ᵣ w idx i) =
        finSum r (fun a => c a *ᵣ v a i) +ᵣ finSum t (fun l => c (r + l) *ᵣ uvec l i) := by
      intro t
      induction t with
      | zero =>
        simp only [Nat.add_zero, finSum, radd_zero]
        apply finSum_congr
        intro a ha
        dsimp only [w]
        split
        · rfl
        · contradiction
      | succ k ihk =>
        have hadd : r + (k + 1) = (r + k) + 1 := by omega
        rw [hadd, finSum_succ, ihk, finSum_succ, radd_assoc]
        congr 1
        dsimp only [w]
        split
        · omega
        · have hsub : r + k - r = k := by omega
          rw [hsub]
    rw [← hsum_rs]
    exact hsplit_len (n - r + 1)
  let b : Nat → K := fun l => c (r + l)
  have hb_nz : ∃ l, l < n - r + 1 ∧ b l ≠ z K := by
    apply Classical.byContradiction
    intro hnone
    have hb_zero : ∀ l, l < n - r + 1 → c (r + l) = z K := by
      intro l hl
      exact Classical.byContradiction (fun hnz => hnone ⟨l, hl, hnz⟩)
    have hv_zero_comb : ∀ i, i < n → finSum r (fun a => c a *ᵣ v a i) = z K := by
      intro i hi
      have h0 := hw_dep i hi
      rw [hsplit i] at h0
      have hb_part : finSum (n - r + 1) (fun l => c (r + l) *ᵣ uvec l i) = z K := by
        apply finSum_eq_zero
        intro l hl
        rw [hb_zero l hl, zero_rmul]
      rw [hb_part, radd_zero] at h0
      exact h0
    have ha_zero := hv_indep c hv_zero_comb
    by_cases hjr : j_nz < r
    · exact hcj_nz (ha_zero j_nz hjr)
    · have hl_lt : j_nz - r < n - r + 1 := by omega
      have hj_eq : r + (j_nz - r) = j_nz := by omega
      have h0 := hb_zero (j_nz - r) hl_lt
      rw [hj_eq] at h0
      exact hcj_nz h0
  refine ⟨b, hb_nz, ?_⟩
  intro i hi
  have himg := matVec_linComb M n (n - r + 1) b uvec i
  rw [himg]
  let vcomb : Poly K := fun j => finSum r (fun a => c a *ᵣ v a j)
  let ucomb : Poly K := fun j => finSum (n - r + 1) (fun l => b l *ᵣ uvec l j)
  have hzero_on_n : ∀ j, j < n → ucomb j = -ᵣ(vcomb j) := by
    intro j hj
    have h0 := hw_dep j hj
    rw [hsplit j] at h0
    have hadd_zero : vcomb j +ᵣ ucomb j = z K := h0
    have h1 := congrArg (fun x => (-ᵣ(vcomb j)) +ᵣ x) hadd_zero
    rw [← radd_assoc, radd_left_neg, zero_radd, radd_zero] at h1
    exact h1
  have hneg_sum : ∀ t (f : Nat → K), finSum t (fun j => -ᵣ(f j)) = -ᵣ(finSum t f) := by
    intro t f
    induction t with
    | zero => simp [finSum, rneg_zero]
    | succ q ihq =>
      simp only [finSum]
      rw [ihq, rneg_radd]
  have hmat_eq : matVec M n ucomb i = finSum r (fun a => (-ᵣ(c a)) *ᵣ matVec M n (v a) i) := by
    calc
      matVec M n ucomb i
        = finSum n (fun j => M i j *ᵣ ucomb j) := rfl
      _ = finSum n (fun j => M i j *ᵣ (-ᵣ(vcomb j))) := by
            apply finSum_congr
            intro j hj
            rw [hzero_on_n j hj]
      _ = finSum n (fun j => -ᵣ(M i j *ᵣ vcomb j)) := by
            apply finSum_congr
            intro j _
            exact rmul_rneg _ _
      _ = -ᵣ(finSum n (fun j => M i j *ᵣ vcomb j)) := hneg_sum n _
      _ = -ᵣ(finSum r (fun a => c a *ᵣ matVec M n (v a) i)) := by
            congr 1
            exact (matVec_linComb M n r c v i).symm
      _ = finSum r (fun a => (-ᵣ(c a)) *ᵣ matVec M n (v a) i) := by
            rw [← hneg_sum r _]
            apply finSum_congr
            intro a _
            exact (rneg_rmul (c a) _).symm
  rw [hmat_eq]
  apply finSum_eq_zero
  intro a ha
  rw [hv_ker a ha i hi, rmul_zero]

/-- Theorem 1.1(2) of Paper 4 (Rectangular Cartier Rank Collapse & Exterior-Power Annihilation):
    For any field K, integer p >= 2, d >= 1, M <= p*d - 2, k1 >= k2 >= 0,
    N = p*k1 + (p-1)*d - k2 <= M, and Q = Q_S * R_S in im(d/dY) with R_S of exact
    degree m <= M - N, the (d - 1 + k1) x (d - 1 + k2) rectangular Cartier matrix
    C_{d+k1, d+k2}^{(p)}(Q_S) has rank at most d - 2 - (k1 - k2) <= d - 2,
    so every (d - 1)-tuple of vectors in its image is linearly dependent
    (annihilating Lambda^{d-1} C_{d+k1, d+k2}^{(p)}(Q_S)). -/
theorem theorem_1_1_rank_collapse
    {p d M k1 k2 N m : Nat}
    (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hM : M ≤ p * d - 2)
    (hk : k2 ≤ k1)
    (hN_def : N = p * k1 + (p - 1) * d - k2)
    (hN_le : N ≤ M)
    (hm_le : m ≤ M - N)
    {Q Q_S R_S : Poly K}
    (hQ_deriv : ∀ t : Nat, Q (p * t + p - 1) = z K)
    (hfact : polyMul Q_S R_S = Q)
    (hR_le : DegLe R_S m)
    (hR_lead : R_S m ≠ z K)
    (uvec : Nat → Poly K) :
    let L1 := d - 1 + k1
    let L2 := d - 1 + k2
    let s := L2 - (k1 + 1) + 1
    s ≤ d - 1 ∧
    ∃ b : Nat → K,
      (∃ l, l < s ∧ b l ≠ z K) ∧
      ∀ i, i < L1 → finSum s (fun l => b l *ᵣ matVec (cartierMat p Q_S) L2 (uvec l) i) = z K := by
  intro L1 L2 s
  subst hN_def
  have hpd := mul_pred_add_self p d (by omega)
  have hk_bound : k2 ≤ p * k1 := Nat.le_trans hk (Nat.le_mul_of_pos_left k1 (by omega))
  have h_pd2 : 2 ≤ p * d := by
    have : 2 * 1 ≤ p * d := Nat.mul_le_mul hp hd
    omega
  have h_pd_eq : p * d - 2 + 2 = p * d := Nat.sub_add_cancel h_pd2
  have h_nk : (p * k1 + (p - 1) * d - k2) + k2 = p * k1 + (p - 1) * d := Nat.sub_add_cancel (by omega)
  have h_mn : (M - (p * k1 + (p - 1) * d - k2)) + (p * k1 + (p - 1) * d - k2) = M := Nat.sub_add_cancel hN_le
  have hd2 : 2 ≤ d := by omega
  have hL2_pos : 1 ≤ L2 := by omega
  have hdeg_m : p * k1 + m ≤ d - 2 + k2 := by omega
  have hk1_le : k1 ≤ p * k1 := Nat.le_mul_of_pos_left k1 (by omega)
  have hr_le : k1 + 1 ≤ L2 := by dsimp only [L2]; omega
  have hs_le : s ≤ d - 1 := by
    dsimp only [s, L2]
    omega
  refine ⟨hs_le, ?_⟩
  let v : Nat → Poly K := fun a => shiftMul (p * a) R_S
  have hR_le_MN : DegLe R_S (M - (p * k1 + (p - 1) * d - k2)) := degLe_mono hm_le hR_le
  have hv_deg : ∀ a, a < k1 + 1 → DegLe (v a) (L2 - 1) := by
    intro a ha
    have ha_le : a ≤ k1 := Nat.le_of_lt_succ ha
    have h_res := rect_kernel_deg_le hp hd hM hk ha_le rfl hN_le hR_le_MN
    have heq : d - 2 + k2 = L2 - 1 := by dsimp only [L2]; omega
    rw [← heq]
    exact h_res
  have hv_bound : ∀ a, a < k1 + 1 → p * a + m < L2 := by
    intro a ha
    have hpa : p * a ≤ p * k1 := Nat.mul_le_mul_left p (Nat.le_of_lt_succ ha)
    dsimp only [L2]
    omega
  have hv_indep : LinIndepOn K (k1 + 1) L2 v :=
    strict_deg_lin_indep (by omega : 1 ≤ p) hR_le hR_lead (k1 + 1) L2 hv_bound
  have hv_ker : ∀ a, a < k1 + 1 → ∀ i, i < L1 → matVec (cartierMat p Q_S) L2 (v a) i = z K := by
    intro a ha i _
    exact rect_kernel_mem (by omega : 1 ≤ p) hQ_deriv hfact (hv_deg a ha) hL2_pos i
  exact rank_collapse_image_dep hr_le (cartierMat p Q_S) v hv_indep hv_ker uvec

/-- Theorem 1.5(1) of Paper 4 (Sharp Boundary M = p * d Strictly Sub-Diagonal Collapse):
    At M = p * d, for every strictly sub-diagonal pair k1 > k2 >= 0,
    the k1 polynomials {Y^(p*a) R_S(Y) : 0 <= a < k1} span a k1-dimensional kernel
    inside V_{d - 1 + k2}, forcing rank <= d - 1 - (k1 - k2) <= d - 2 < d - 1. -/
theorem theorem_1_5_boundary_rank_collapse
    {p d k1 k2 N m : Nat}
    (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hk : k2 < k1)
    (hN_def : N = p * k1 + (p - 1) * d - k2)
    (hN_le : N ≤ p * d)
    (hm_le : m ≤ p * d - N)
    {Q Q_S R_S : Poly K}
    (hQ_deriv : ∀ t : Nat, Q (p * t + p - 1) = z K)
    (hfact : polyMul Q_S R_S = Q)
    (hR_le : DegLe R_S m)
    (hR_lead : R_S m ≠ z K)
    (uvec : Nat → Poly K) :
    let L1 := d - 1 + k1
    let L2 := d - 1 + k2
    let s := L2 - k1 + 1
    s ≤ d - 1 ∧
    ∃ b : Nat → K,
      (∃ l, l < s ∧ b l ≠ z K) ∧
      ∀ i, i < L1 → finSum s (fun l => b l *ᵣ matVec (cartierMat p Q_S) L2 (uvec l) i) = z K := by
  intro L1 L2 s
  subst hN_def
  have hpd := mul_pred_add_self p d (by omega)
  have hk_bound : k2 ≤ p * k1 := by
    have : k1 ≤ p * k1 := Nat.le_mul_of_pos_left k1 (by omega)
    omega
  have hp_mul : p * (k1 - 1) + p = p * k1 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one]
    have h1 : k1 - 1 + 1 = k1 := by omega
    rw [h1]
  have h_nk : (p * k1 + (p - 1) * d - k2) + k2 = p * k1 + (p - 1) * d := Nat.sub_add_cancel (by omega)
  have h_pdn : (p * d - (p * k1 + (p - 1) * d - k2)) + (p * k1 + (p - 1) * d - k2) = p * d :=
    Nat.sub_add_cancel hN_le
  have hk1_prev : k1 - 1 ≤ p * (k1 - 1) := Nat.le_mul_of_pos_left (k1 - 1) (by omega)
  have h_pm2 : p - 2 + 2 = p := Nat.sub_add_cancel hp
  have hd_ge1 : 1 ≤ d := hd
  have hdeg_m : p * (k1 - 1) + m ≤ d + k2 - p := by omega
  have hL2_pos : 1 ≤ L2 := by omega
  have hr_le : k1 ≤ L2 := by dsimp only [L2]; omega
  have hs_le : s ≤ d - 1 := by
    dsimp only [s, L2]
    omega
  refine ⟨hs_le, ?_⟩
  let v : Nat → Poly K := fun a => shiftMul (p * a) R_S
  have hR_le_MN : DegLe R_S (p * d - (p * k1 + (p - 1) * d - k2)) := degLe_mono hm_le hR_le
  have hv_deg : ∀ a, a < k1 → DegLe (v a) (L2 - 1) := by
    intro a ha
    have ha_le : a ≤ k1 - 1 := by omega
    have hpa : p * a ≤ p * (k1 - 1) := Nat.mul_le_mul_left p ha_le
    have hdeg_bound : p * a + (p * d - (p * k1 + (p - 1) * d - k2)) ≤ L2 - 1 := by
      dsimp only [L2]
      omega
    exact degLe_mono hdeg_bound (degLe_shiftMul (s := p * a) hR_le_MN)
  have hv_bound : ∀ a, a < k1 → p * a + m < L2 := by
    intro a ha
    have ha_le : a ≤ k1 - 1 := by omega
    have hpa : p * a ≤ p * (k1 - 1) := Nat.mul_le_mul_left p ha_le
    dsimp only [L2]
    omega
  have hv_indep : LinIndepOn K k1 L2 v :=
    strict_deg_lin_indep (by omega : 1 ≤ p) hR_le hR_lead k1 L2 hv_bound
  have hv_ker : ∀ a, a < k1 → ∀ i, i < L1 → matVec (cartierMat p Q_S) L2 (v a) i = z K := by
    intro a ha i _
    exact rect_kernel_mem (by omega : 1 ≤ p) hQ_deriv hfact (hv_deg a ha) hL2_pos i
  exact rank_collapse_image_dep hr_le (cartierMat p Q_S) v hv_indep hv_ker uvec

end RankCollapse

-- ============================================================================
-- 7. Theorem 1.2: Universal Graded Nilpotency and Semilinear Vanishing
-- ============================================================================

section Nilpotency

/-- Any graded operator on degree levels 0..L that vanishes on all diagonal and
    sub-diagonal blocks (k1 >= k2) has t-fold iterate vanishing whenever k1 + t > k2,
    forcing global nilpotency Psi^(L + 1) = 0 and Psi^r = 0 for all r > L. -/
theorem theorem_1_2_nilpotency
    {K : Type} [CommRing K]
    (L : Nat)
    (Psi : Nat → Nat → K)
    (hstrict : ∀ k1 k2, k2 ≤ k1 → Psi k1 k2 = z K) :
    ∀ (t : Nat) (iter : Nat → Nat → Nat → K),
      (∀ k1 k2, iter 0 k1 k2 = if k1 = k2 then u K else z K) →
      (∀ s k1 k2, iter (s + 1) k1 k2 =
        finSum (L + 1) (fun mid => Psi k1 mid *ᵣ iter s mid k2)) →
      ∀ k1 k2, k2 ≤ L → k2 < k1 + t → iter t k1 k2 = z K := by
  intro t iter h0 hsucc
  induction t with
  | zero =>
    intro k1 k2 _ hk
    rw [h0]
    split
    · omega
    · rfl
  | succ s ih =>
    intro k1 k2 hk2L hlt
    rw [hsucc]
    apply finSum_eq_zero
    intro mid _
    by_cases hmid_le : mid ≤ k1
    · rw [hstrict k1 mid hmid_le, zero_rmul]
    · have hk1_lt : k1 < mid := Nat.lt_of_not_ge hmid_le
      have hs_lt : k2 < mid + s := by omega
      rw [ih mid k2 hk2L hs_lt, rmul_zero]

theorem theorem_1_2_semilinear_vanishing
    {K : Type} [CommRing K]
    (L r : Nat) (hr : L < r)
    (Psi : Nat → Nat → K)
    (hstrict : ∀ k1 k2, k2 ≤ k1 → Psi k1 k2 = z K)
    (iter : Nat → Nat → Nat → K)
    (h0 : ∀ k1 k2, iter 0 k1 k2 = if k1 = k2 then u K else z K)
    (hsucc : ∀ s k1 k2, iter (s + 1) k1 k2 =
      finSum (L + 1) (fun mid => Psi k1 mid *ᵣ iter s mid k2))
    (k1 k2 : Nat) (hk2L : k2 ≤ L) :
    iter r k1 k2 = z K :=
  theorem_1_2_nilpotency L Psi hstrict r iter h0 hsucc k1 k2 hk2L (by omega)

end Nilpotency

end CartierCollapse

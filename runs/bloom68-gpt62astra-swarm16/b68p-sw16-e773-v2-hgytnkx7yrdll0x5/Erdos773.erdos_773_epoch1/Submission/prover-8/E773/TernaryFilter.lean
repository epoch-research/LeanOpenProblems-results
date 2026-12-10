import Submission.E773.Base

/-! # An exact finite Fourier filter for a signed ternary relation

The positive-sign character is `E773.e`.  The frequencies `(k/D + j)/P`,
with `k < D` and `j < P`, enumerate the full grid of denominator `D*P`.
Thus their unnormalized character sum detects divisibility by `D*P`, not
just by `P`.  On a bounded box this is an exact test for equality to zero.
-/

noncomputable section

namespace E773.TernaryFilter
open Finset

private theorem e_eq_exp (t : ℝ) :
    e t = Complex.exp ((t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
  unfold e
  congr 1
  push_cast
  ring

/-- Addition of real phases multiplies the corresponding complex characters. -/
theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp only [e_eq_exp, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The exact periods of the positive-sign character. -/
theorem e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ a : ℤ, t = (a : ℝ) := by
  rw [e_eq_exp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by simp⟩

theorem e_intCast (a : ℤ) : e (a : ℝ) = 1 := (e_eq_one_iff _).mpr ⟨a, rfl⟩

theorem e_zero : e 0 = 1 := by simpa using e_intCast 0

/-- The shift is an arbitrary signed integer. -/
theorem e_add_int (t : ℝ) (a : ℤ) : e (t + (a : ℝ)) = e t := by
  rw [e_add, e_intCast, mul_one]

/-- Integer shifts are invisible even after evaluation at an integer root. -/
theorem e_shift_mul_int (t : ℝ) (a z : ℤ) :
    e ((t + (a : ℝ)) * z) = e (t * z) := by
  rw [add_mul, ← Int.cast_mul, e_add_int]

theorem e_nat_mul (n : ℕ) (t : ℝ) : e ((n : ℝ) * t) = e t ^ n := by
  rw [e_eq_exp, e_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- An exact signed divisibility test, using real division inside `e`. -/
theorem e_div_eq_one_iff {M : ℕ} (hM : 0 < M) (s : ℤ) :
    e ((s : ℝ) / M) = 1 ↔ (M : ℤ) ∣ s := by
  have h : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [e_eq_one_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have he := (div_eq_iff h).mp hv
    rw [mul_comm] at he
    exact_mod_cast he
  · rintro ⟨v, rfl⟩
    refine ⟨v, (div_eq_iff h).mpr ?_⟩
    push_cast
    ring

/-- Orthogonality on the full cyclic grid, in unnormalized counting measure. -/
theorem sum_e_range {M : ℕ} (hM : 0 < M) (s : ℤ) :
    (∑ n ∈ range M, e (((n : ℝ) / M) * s)) =
      if (M : ℤ) ∣ s then (M : ℂ) else 0 := by
  have hpow : e ((s : ℝ) / M) ^ M = 1 := by
    rw [← e_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hM.ne'), e_intCast]
  have hterm (n : ℕ) : ((n : ℝ) / M) * s = n * ((s : ℝ) / M) := by ring
  simp_rw [hterm, e_nat_mul]
  by_cases h : (M : ℤ) ∣ s
  · simp [h, (e_div_eq_one_iff hM s).mpr h]
  · rw [if_neg h, geom_sum_eq ((e_div_eq_one_iff hM s).not.mpr h), hpow]
    simp

/-- Reindexing needs neither coprimality nor a modular inverse. -/
theorem sum_range_blocks {A : Type*} [AddCommMonoid A] (D P : ℕ) (f : ℕ → A) :
    (∑ k ∈ range D, ∑ j ∈ range P, f (k + D * j)) = ∑ n ∈ range (D * P), f n := by
  rw [sum_comm]
  induction P with
  | zero => simp
  | succ P ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
    simp only [Nat.add_comm (D * P)]

/-- The fractional-offset parameter is exactly the usual mixed-radix parameter. -/
theorem grid_eq_fraction {D P : ℕ} (hD : 0 < D) (hP : 0 < P) (k j : ℕ) :
    ((k : ℝ) / D + j) / P = ((k + D * j : ℕ) : ℝ) / (D * P : ℕ) := by
  push_cast
  field_simp [hD.ne', hP.ne']

/-- Exact orthogonality for the two grid coordinates, including possible aliasing. -/
theorem sum_e_grid {D P : ℕ} (hD : 0 < D) (hP : 0 < P) (s : ℤ) :
    (∑ k ∈ range D, ∑ j ∈ range P, e ((((k : ℝ) / D + j) / P) * s)) =
      if ((D * P : ℕ) : ℤ) ∣ s then (D : ℂ) * P else 0 := by
  simp_rw [grid_eq_fraction hD hP]
  rw [sum_range_blocks D P (fun n ↦ e (((n : ℝ) / (D * P : ℕ)) * s)),
    sum_e_range (Nat.mul_pos hD hP), Nat.cast_mul (α := ℂ)]

/-- Divisibility in the signed interval of radius strictly less than the period. -/
theorem dvd_iff_zero_of_natAbs_lt {M : ℕ} {s : ℤ} (hs : s.natAbs < M) :
    (M : ℤ) ∣ s ↔ s = 0 :=
  ⟨fun h ↦ Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hs, fun h ↦ h ▸ dvd_zero _⟩

/-- With no wraparound, the two grid coordinates give an integer equality filter. -/
theorem sum_e_grid_of_lt {D P : ℕ} (hD : 0 < D) (hP : 0 < P) (s : ℤ)
    (hs : s.natAbs < D * P) :
    (∑ k ∈ range D, ∑ j ∈ range P, e ((((k : ℝ) / D + j) / P) * s)) =
      if s = 0 then (D : ℂ) * P else 0 := by
  simp only [sum_e_grid hD hP, dvd_iff_zero_of_natAbs_lt hs]

/-- The normalized, positive-sign transform on `B`. Its denominator is the radius,
not the cardinality of `B`. -/
def amplitude (N : ℕ) (B : Finset ℤ) (F : Wave) (t : ℝ) : ℂ :=
  (∑ z ∈ B, F z * e (t * (z : ℝ))) / (N : ℂ)

/-- Real shifts of the argument are modulations of the original weights. -/
theorem amplitude_add (N : ℕ) (B : Finset ℤ) (F : Wave) (t s : ℝ) :
    amplitude N B F (t + s) = amplitude N B (fun z ↦ F z * e (s * z)) t := by
  unfold amplitude
  congr 1
  apply sum_congr rfl; intro z _
  rw [add_mul, e_add]
  ring

theorem amplitude_add_int (N : ℕ) (B : Finset ℤ) (F : Wave) (t : ℝ) (a : ℤ) :
    amplitude N B F (t + (a : ℝ)) = amplitude N B F t := by
  simp only [amplitude, e_shift_mul_int]

theorem amplitude_rootBox (Y : ℕ) (F : Wave) (t : ℝ) :
    amplitude (rootN Y) (rootBox Y) F t = mean Y (fun z ↦ F z * e (t * z)) := rfl

/-- The unaveraged register sum at a fixed real offset `θ`. -/
def gridRow (N P : ℕ) (B : Finset ℤ) (c₁ c₂ c₃ : ℤ) (F₁ F₂ F₃ : Wave) (θ : ℝ) : ℂ :=
  ∑ j ∈ range P, amplitude N B F₁ ((c₁ : ℝ) * (θ + j) / P) *
    amplitude N B F₂ ((c₂ : ℝ) * (θ + j) / P) * amplitude N B F₃ ((c₃ : ℝ) * (θ + j) / P)

private theorem clear_three_div {n : ℂ} (hn : n ≠ 0) (a b c : ℂ) :
    n ^ 3 * (a / n * (b / n) * (c / n)) = a * b * c := by
  field_simp

private theorem expand_product {N : ℕ} (hN : 0 < N) (B : Finset ℤ) (c₁ c₂ c₃ : ℤ)
    (F₁ F₂ F₃ : Wave) (t : ℝ) :
    (N : ℂ) ^ 3 * (amplitude N B F₁ (c₁ * t) * amplitude N B F₂ (c₂ * t) *
      amplitude N B F₃ (c₃ * t)) =
    ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B,
      F₁ x * F₂ y * F₃ z * e (t * ((c₁ * x + c₂ * y + c₃ * z : ℤ) : ℝ)) := by
  unfold amplitude
  rw [clear_three_div (by exact_mod_cast hN.ne')]
  rw [sum_mul_sum]
  simp_rw [sum_mul, mul_sum]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro z _
  have he : t * ((c₁ * x + c₂ * y + c₃ * z : ℤ) : ℝ) =
      (c₁ : ℝ) * t * x + (c₂ : ℝ) * t * y + (c₃ : ℝ) * t * z := by push_cast; ring
  rw [he, e_add, e_add]
  ring

private theorem swap_grid_box {A : Type*} [AddCommMonoid A] (D P : ℕ) (B : Finset ℤ)
    (f : ℕ → ℕ → ℤ → ℤ → ℤ → A) :
    (∑ k ∈ range D, ∑ j ∈ range P, ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, f k j x y z) =
      ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ k ∈ range D, ∑ j ∈ range P, f k j x y z := by
  simpa only [sum_product] using
    (sum_comm (s := range D ×ˢ range P) (t := B ×ˢ (B ×ˢ B))
      (f := fun p q ↦ f p.1 p.2 q.1 q.2.1 q.2.2))

/-- Denominator-cleared Fourier identity *before* the no-wrap bound: the left
side selects the relation modulo `D*P`. -/
theorem grid_filter_mul {N D P : ℕ} (hN : 0 < N) (hD : 0 < D) (hP : 0 < P)
    (B : Finset ℤ) (c₁ c₂ c₃ : ℤ) (F₁ F₂ F₃ : Wave) :
    (N : ℂ) ^ 3 * (∑ k ∈ range D, gridRow N P B c₁ c₂ c₃ F₁ F₂ F₃ ((k : ℝ) / D)) =
      (D : ℂ) * P * (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B,
        if ((D * P : ℕ) : ℤ) ∣ c₁ * x + c₂ * y + c₃ * z then F₁ x * F₂ y * F₃ z else 0) := by
  calc
    _ = ∑ k ∈ range D, ∑ j ∈ range P, ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B,
        F₁ x * F₂ y * F₃ z * e ((((k : ℝ) / D + j) / P) *
          ((c₁ * x + c₂ * y + c₃ * z : ℤ) : ℝ)) := by
      simp only [gridRow, mul_sum]
      apply sum_congr rfl; intro k _
      apply sum_congr rfl; intro j _
      simpa only [← mul_div_assoc] using
        expand_product hN B c₁ c₂ c₃ F₁ F₂ F₃ (((k : ℝ) / D + j) / P)
    _ = _ := by
      rw [swap_grid_box]
      simp only [mul_sum]
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      apply sum_congr rfl; intro z _
      simp only [← mul_sum, sum_e_grid hD hP]
      split_ifs <;> simp [mul_comm]

private theorem scale_filter {N D P S R : ℂ} (hD : D ≠ 0) (hP : P ≠ 0)
    (U : ℂ) (h : N ^ 3 * R = D * P * S) :
    S / U ^ 2 = N ^ 3 / (P * U ^ 2) * (1 / D) * R := by
  have hS : S = (N ^ 3 * R) / (D * P) := by
    apply (eq_div_iff (mul_ne_zero hD hP)).mpr
    rw [h, mul_comm S]
  rw [hS]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The normalized identity with only a pointwise no-wrap assumption on the
signed linear form. The register sum `gridRow` is not divided by `P`. -/
theorem ternary_filter_of_lt {N D P : ℕ} (hN : 0 < N) (hD : 0 < D) (hP : 0 < P)
    (B : Finset ℤ) (c₁ c₂ c₃ : ℤ)
    (hs : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, (c₁ * x + c₂ * y + c₃ * z).natAbs < D * P)
    (F₁ F₂ F₃ : Wave) (U : ℂ) :
    (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B,
      if c₁ * x + c₂ * y + c₃ * z = 0 then F₁ x * F₂ y * F₃ z else 0) / U ^ 2 =
      (N : ℂ) ^ 3 / ((P : ℂ) * U ^ 2) * (1 / (D : ℂ)) *
        ∑ k ∈ range D, gridRow N P B c₁ c₂ c₃ F₁ F₂ F₃ ((k : ℝ) / D) := by
  apply scale_filter (by exact_mod_cast hD.ne') (by exact_mod_cast hP.ne')
  refine (grid_filter_mul hN hD hP B c₁ c₂ c₃ F₁ F₂ F₃).trans ?_
  congr 1
  apply sum_congr rfl; intro x hx
  apply sum_congr rfl; intro y hy
  apply sum_congr rfl; intro z hz
  simp only [dvd_iff_zero_of_natAbs_lt (hs x hx y hy z hz)]

/-- Uniform bound for the signed linear form on the integer root box. -/
theorem linear_natAbs_le {N : ℕ} {B : Finset ℤ} (hB : B ⊆ Icc (-(N : ℤ)) N)
    (c₁ c₂ c₃ : ℤ) {x y z : ℤ} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    (c₁ * x + c₂ * y + c₃ * z).natAbs ≤ (c₁.natAbs + c₂.natAbs + c₃.natAbs) * N := by
  have hb (a : ℤ) (ha : a ∈ B) : a.natAbs ≤ N := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact abs_le.mpr (mem_Icc.mp (hB ha))
  calc
    _ ≤ (c₁ * x + c₂ * y).natAbs + (c₃ * z).natAbs := Int.natAbs_add_le _ _
    _ ≤ (c₁ * x).natAbs + (c₂ * y).natAbs + (c₃ * z).natAbs :=
      Nat.add_le_add_right (Int.natAbs_add_le _ _) _
    _ ≤ c₁.natAbs * N + c₂.natAbs * N + c₃.natAbs * N := by
      simp only [Int.natAbs_mul]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (hb x hx))
        (Nat.mul_le_mul_left _ (hb y hy))) (Nat.mul_le_mul_left _ (hb z hz))
    _ = _ := by ring

/-- **Exact ternary filter.** There are no sign, size, divisibility, or
coprimality requirements on the coefficients. The finite set need not contain
all the points of the box. `U` may in particular be a positive natural cast
to `ℂ`; only `N`, `P`, and `D` are canceled. -/
theorem ternary_filter {N D P : ℕ} {B : Finset ℤ} (hN : 0 < N) (hP : 0 < P)
    (hB : B ⊆ Icc (-(N : ℤ)) N) (c₁ c₂ c₃ : ℤ)
    (hD : (c₁.natAbs + c₂.natAbs + c₃.natAbs) * N < D) (F₁ F₂ F₃ : Wave) (U : ℂ) :
    (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B,
      if c₁ * x + c₂ * y + c₃ * z = 0 then F₁ x * F₂ y * F₃ z else 0) / U ^ 2 =
      (N : ℂ) ^ 3 / ((P : ℂ) * U ^ 2) * (1 / (D : ℂ)) *
        ∑ k ∈ range D, ∑ j ∈ range P,
          amplitude N B F₁ ((c₁ : ℝ) * ((k : ℝ) / D + j) / P) *
          amplitude N B F₂ ((c₂ : ℝ) * ((k : ℝ) / D + j) / P) *
          amplitude N B F₃ ((c₃ : ℝ) * ((k : ℝ) / D + j) / P) := by
  apply ternary_filter_of_lt hN (Nat.zero_lt_of_lt hD) hP B c₁ c₂ c₃ _ F₁ F₂ F₃ U
  intro x hx y hy z hz
  exact (linear_natAbs_le hB c₁ c₂ c₃ hx hy hz).trans_lt (hD.trans_le (Nat.le_mul_of_pos_right D hP))

/-- Specialization to the root and parameter scales of `E773.Base`. Parity
masks, if needed, can be included in the three input waves. -/
theorem rootBox_filter {Y D P : ℕ} (hY : 0 < Y) (hP : 0 < P) (c₁ c₂ c₃ : ℤ)
    (hD : (c₁.natAbs + c₂.natAbs + c₃.natAbs) * rootN Y < D) (F₁ F₂ F₃ : Wave) :
    (∑ x ∈ rootBox Y, ∑ y ∈ rootBox Y, ∑ z ∈ rootBox Y,
      if c₁ * x + c₂ * y + c₃ * z = 0 then F₁ x * F₂ y * F₃ z else 0) / (longU Y : ℂ) ^ 2 =
      (rootN Y : ℂ) ^ 3 / ((P : ℂ) * (longU Y : ℂ) ^ 2) * (1 / (D : ℂ)) *
        ∑ k ∈ range D, gridRow (rootN Y) P (rootBox Y) c₁ c₂ c₃ F₁ F₂ F₃ ((k : ℝ) / D) :=
  ternary_filter (N := rootN Y) (pow_pos hY _) hP (erase_subset 0 (intBox (rootN Y)))
    c₁ c₂ c₃ hD F₁ F₂ F₃ (longU Y)

end E773.TernaryFilter

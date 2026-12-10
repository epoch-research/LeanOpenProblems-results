import Submission.ShellBase
import Submission.ShellRows

/-!
# Catalog of norm words on affine digit windows

The digit at time zero fixes the intercept, and the digits at times zero and
one fix the integer slope. Consequently the three coefficients of the squared
norm are bounded independently of the start, the step and the time horizon.
For the complementary large-gap branch, `gap_multiplicity` bounds label
counts by partitioning the time indices into blocks.
-/

namespace SC138

noncomputable section
open Finset

/-- Radius of the symmetric integer box used for each quadratic coefficient. -/
abbrev affineCoeffRadius (m R : ℕ) : ℕ := 4 * (m + 1) * (R + 1)^2

/-- The first two snapshots bound *any* choice of affine digit coefficients. -/
theorem affineDigits_bounds {m k L R a d : ℕ} (hk : 2 ≤ k) (hR : 0 < R)
    {A V : Fin m → ℤ} (h : ∀ t : Fin k, ∀ i,
      digi L R (point a d t) i = A i + (t : ℤ) * V i) (i : Fin m) :
    0 ≤ A i ∧ A i < (R : ℤ) ∧ |V i| < (R : ℤ) := by
  let t₀ : Fin k := ⟨0, by omega⟩
  let t₁ : Fin k := ⟨1, by omega⟩
  have h₀ := digi_mem_range (L := L) (n := point a d t₀) hR i
  have h₁ := digi_mem_range (L := L) (n := point a d t₁) hR i
  simp only [h, t₀, Nat.cast_zero, zero_mul, add_zero] at h₀
  simp only [h, t₁, Nat.cast_one, one_mul] at h₁
  exact ⟨h₀.1, h₀.2, abs_lt.mpr ⟨by omega, by omega⟩⟩

/-- Expansion of the actual norm (constant, linear, quadratic coefficient in order). -/
theorem normKey_eq_quadratic {m k L R a d : ℕ} {A V : Fin m → ℤ}
    (h : ∀ t : Fin k, ∀ i, digi L R (point a d t) i = A i + (t : ℤ) * V i)
    (t : Fin k) :
    normKey m L R (point a d t) =
      (∑ i, A i ^ 2) + (∑ i, 2 * A i * V i) * (t : ℤ) + (∑ i, V i ^ 2) * (t : ℤ)^2 := by
  simp only [normKey, h, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Coordinate bounds imply a common box for all three coefficients. -/
theorem affineNorm_coefficients {m R : ℕ} (A V : Fin m → ℤ)
    (hA : ∀ i, |A i| ≤ (R : ℤ)) (hV : ∀ i, |V i| ≤ (R : ℤ)) :
    |∑ i, A i ^ 2| ≤ (affineCoeffRadius m R : ℤ) ∧
    |∑ i, 2 * A i * V i| ≤ (affineCoeffRadius m R : ℤ) ∧
    |∑ i, V i ^ 2| ≤ (affineCoeffRadius m R : ℤ) := by
  have sumBound (f : Fin m → ℤ) (hf : ∀ i, |f i| ≤ 2 * (R : ℤ)^2) :
      |∑ i, f i| ≤ (affineCoeffRadius m R : ℤ) := calc
    _ ≤ ∑ i, |f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin m, 2 * (R : ℤ)^2 := sum_le_sum fun i _ => hf i
    _ = 2 * (m : ℤ) * (R : ℤ)^2 := by simp; ring
    _ ≤ _ := by
      exact_mod_cast (show 2 * m * R^2 ≤ 4 * (m + 1) * (R + 1)^2 by gcongr <;> omega)
  have sqBound (x : ℤ) (hx : |x| ≤ (R : ℤ)) : |x^2| ≤ 2 * (R : ℤ)^2 := calc
    _ = |x|^2 := abs_pow ..
    _ ≤ (R : ℤ)^2 := pow_le_pow_left₀ (abs_nonneg _) hx _
    _ ≤ _ := by linarith only [sq_nonneg (R : ℤ)]
  have mixed (i : Fin m) : |2 * A i * V i| ≤ 2 * (R : ℤ)^2 := calc
    _ = 2 * (|A i| * |V i|) := by norm_num [abs_mul, mul_assoc]
    _ ≤ 2 * ((R : ℤ) * R) := mul_le_mul_of_nonneg_left
      (mul_le_mul (hA i) (hV i) (abs_nonneg _) (Nat.cast_nonneg R)) (by decide)
    _ = _ := by ring
  exact ⟨sumBound _ (fun i => sqBound _ (hA i)), sumBound _ mixed,
    sumBound _ (fun i => sqBound _ (hV i))⟩

/-- Evaluate a triple of coefficients, ordered by increasing degree. -/
def normQuadWord (k : ℕ) (c : ℤ × ℤ × ℤ) (t : Fin k) : ℤ :=
  c.1 + c.2.1 * (t : ℤ) + c.2.2 * (t : ℤ)^2

/-- One explicit library, independent of the start, step and even the scaling `L`.
Keep the box opaque to elaboration: using its membership theorem on numerical
parameters should not evaluate an enormous `Finset.product`. -/
@[irreducible] def affineNormLib (m k R : ℕ) : Finset (Fin k → ℤ) :=
  let B := (affineCoeffRadius m R : ℤ)
  let I := Icc (-B) B
  (I ×ˢ (I ×ˢ I)).image (normQuadWord k)

theorem affineNormLib_card_le (m k R : ℕ) : (affineNormLib m k R).card ≤ quadBound m R := by
  have card_box (b : ℕ) : (Icc (-(b : ℤ)) (b : ℤ)).card = 2*b + 1 := by
    rw [Int.card_Icc]; omega
  unfold affineNormLib
  apply card_image_le.trans_eq
  rw [card_product, card_product, card_box]
  unfold affineCoeffRadius quadBound
  ring

/-- Every affine digit window has its entire norm word in the explicit library. -/
theorem normKey_mem_affineNormLib {m k L R a d : ℕ} (hk : 2 ≤ k) (hR : 0 < R)
    (ha : ∃ A V : Fin m → ℤ, ∀ t : Fin k, ∀ i,
      digi L R (point a d t) i = A i + (t : ℤ) * V i) :
    (fun t : Fin k => normKey m L R (point a d t)) ∈ affineNormLib m k R := by
  obtain ⟨A, V, h⟩ := ha
  have hb := affineDigits_bounds hk hR h
  obtain ⟨hc, hl, hq⟩ := affineNorm_coefficients A V
    (fun i => (abs_of_nonneg (hb i).1).trans_le (hb i).2.1.le) (fun i => (hb i).2.2.le)
  unfold affineNormLib
  refine mem_image.mpr ⟨(∑ i, A i ^ 2, ∑ i, 2 * A i * V i, ∑ i, V i ^ 2),
    mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hc), mem_product.mpr
      ⟨mem_Icc.mpr (abs_le.mp hl), mem_Icc.mpr (abs_le.mp hq)⟩⟩, ?_⟩
  exact funext fun t => (normKey_eq_quadratic h t).symm

/-- Uniform quadratic catalog for all starts and steps, with no physical box condition. -/
theorem normKey_affine_catalog {m k L R : ℕ} (hk : 2 ≤ k) (hR : 2 ≤ R) :
    ∃ lib : Finset (Fin k → ℤ), lib.card ≤ quadBound m R ∧ ∀ a d : ℕ,
      (∃ A V : Fin m → ℤ, ∀ t : Fin k, ∀ i,
        digi L R (point a d t) i = A i + (t : ℤ) * V i) →
      (fun t : Fin k => normKey m L R (point a d t)) ∈ lib :=
  ⟨affineNormLib m k R, affineNormLib_card_le .., fun _ _ => normKey_mem_affineNormLib hk (by omega)⟩

/-- Every coordinate may have its own real affine fit. The radix identity
`Xᵢ = R yᵢ - yᵢ₋₁` from `ShellRows` turns this into first-difference
interpolation for each digit. Its intercept and slope are therefore integral. -/
theorem affineDigits_of_affinePhases {m k L R a d : ℕ} (hk : 2 ≤ k) (hR : 2 ≤ R)
    (hY : ∀ i : Fin m, ∃ x v : ℝ, ∀ t : Fin k,
      Int.fract ((L : ℝ) * phases R (point a d t) i) = x + (t : ℝ) * v) :
    ∃ A V : Fin m → ℤ, ∀ t : Fin k, ∀ i,
      digi L R (point a d t) i = A i + (t : ℤ) * V i := by
  let n : Fin k → ℕ := point a d
  let t₀ : Fin k := ⟨0, by omega⟩
  let t₁ : Fin k := ⟨1, by omega⟩
  exact ⟨digi L R (n t₀), fun i => digi L R (n t₁) i - digi L R (n t₀) i,
    digi_affine_of_phases_affine (by omega) hk n hY⟩

/-- A label with gaps greater than `U` occurs at most once in each block of
length `U`. Multiplying the block count by `U` costs at most one extra block. -/
theorem gap_multiplicity {α : Type*} [DecidableEq α] {k U : ℕ} (w : Fin k → α) (hU : U ≤ k)
    (hgap : ∀ s t : Fin k, s < t → w s = w t → U < t.val - s.val) (b : α) :
    wordMultiplicity w b * U ≤ 2 * k := by
  rcases Nat.eq_zero_or_pos U with rfl | hpos
  · simp
  let S := univ.filter fun t => w t = b
  have short {s t : Fin k} (he : s.val / U = t.val / U) : t.val - s.val < U := by
    have hs := Nat.mod_add_div s.val U
    have ht := Nat.mod_add_div t.val U
    rw [he] at hs
    have := Nat.mod_lt t.val hpos
    omega
  have hc : S.card ≤ (range (k / U + 1)).card := by
    apply card_le_card_of_injOn (fun t : Fin k => t.val / U)
    · intro t _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right t.isLt.le))
    · intro s hs t ht he
      have heq : w s = w t := (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · exact ((hgap s t hlt heq).not_ge (short he).le).elim
      · rfl
      · exact ((hgap t s hgt heq.symm).not_ge (short he.symm).le).elim
  have hcount : wordMultiplicity w b ≤ k / U + 1 := by simpa only [card_range] using hc
  calc
    _ ≤ (k / U + 1) * U := Nat.mul_le_mul_right U hcount
    _ = k / U * U + U := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ k + k := Nat.add_le_add (Nat.div_mul_le_self _ _) hU
    _ = _ := (two_mul _).symm

end
end SC138

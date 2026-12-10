import Submission.E773.Defs

/-! # Counting the angles discarded by the angular trim

Since `M² ≤ 16 D`, the common lower bound `d + e` for the long factors of
`U = (d-e)(d+e)` and `V = e(2d)` is at least `M/4`. Each short factor is a
positive integer, so the corresponding bad strip has at most `⌊4M/J⌋`
points per row, with no endpoint error. The signed estimates keep the
normalization by the cardinality of the *original* ensemble.
-/

namespace E773

open scoped BigOperators

private theorem trim_width {M : ℕ} {a : Ang} {b : ℤ}
    (he : 0 < a.2) (hed : a.2 < a.1) (hnorm : (M : ℤ) ^ 2 ≤ 16 * D a)
    (h : b * (a.1 + a.2) < (M : ℤ) ^ 2) : b ≤ 4 * (M : ℤ) := by
  have hd := he.trans hed
  have hlong : (M : ℤ) ≤ 4 * (a.1 + a.2) := by
    apply le_of_sq_le_sq _ (by omega)
    unfold D at hnorm
    nlinarith only [hnorm, mul_pos hd he]
  apply le_of_lt
  apply (mul_lt_mul_iff_of_pos_right (add_pos hd he)).mp
  exact h.trans_le (by nlinarith only [mul_le_mul_of_nonneg_left hlong (Int.natCast_nonneg M)])

/-- Count a strip after an injective choice of its second coordinate. -/
private theorem trim_strip {M J : ℕ} (hJ : 0 < J) (S : Finset Ang) (t : Ang → ℤ)
    (hinj : Function.Injective fun a : Ang => (a.1, t a))
    (hS : ∀ a ∈ S, 0 < a.1 ∧ a.1 ≤ (M : ℤ) ∧ 0 < t a ∧ (J : ℤ) * t a ≤ 4 * M) :
    J * S.card ≤ 4 * M ^ 2 := by
  have hm : Set.MapsTo (fun a : Ang => (a.1, t a)) (↑S)
      (↑(pos M ×ˢ pos (4 * M / J))) := by
    intro a ha
    obtain ⟨hd, hdM, ht, hwidth⟩ := hS a ha
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(show 1 ≤ a.1 by omega), hdM⟩,
      Finset.mem_Icc.mpr ⟨(show 1 ≤ t a by omega), ?_⟩⟩
    rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
    exact (Int.le_ediv_iff_mul_le (by exact_mod_cast hJ)).mpr (by simpa [mul_comm] using hwidth)
  have hc : S.card ≤ M * (4 * M / J) := by
    have hpos (n : ℕ) : (pos n).card = n := by simp [pos, Int.card_Icc]
    simpa only [Finset.card_product, hpos] using Finset.card_le_card_of_injOn _ hm hinj.injOn
  calc
    J * S.card ≤ J * (M * (4 * M / J)) := Nat.mul_le_mul_left _ hc
    _ = M * (J * (4 * M / J)) := by ac_rfl
    _ ≤ M * (4 * M) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = 4 * M ^ 2 := by ring

variable (A : Finset Ang) (M J : ℕ)
variable (hbox : ∀ a ∈ A, 0 < a.2 ∧ a.2 < a.1 ∧ a.1 ≤ (M : ℤ))
variable (hnorm : ∀ a ∈ A, (M : ℤ) ^ 2 ≤ 16 * D a)
include hbox hnorm

/-- The bad-angle count, without any relation between the scale and the trim parameter. -/
theorem trimCount_bad :
    J * (A.filter (fun a => (J : ℤ) * U a < (M : ℤ) ^ 2 ∨ (J : ℤ) * V a < (M : ℤ) ^ 2)).card
      ≤ 8 * M ^ 2 := by
  by_cases hJ : J = 0
  · simp [hJ]
  let S := A.filter fun a => (J : ℤ) * U a < (M : ℤ) ^ 2
  let T' := A.filter fun a => (J : ℤ) * V a < (M : ℤ) ^ 2
  have hS : J * S.card ≤ 4 * M ^ 2 := by
    apply trim_strip (Nat.pos_of_ne_zero hJ) S (fun a => a.1 - a.2)
    · rintro ⟨d, e⟩ ⟨d', e'⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · intro a ha
      obtain ⟨ha, hu⟩ := Finset.mem_filter.mp ha
      obtain ⟨he, hed, hdM⟩ := hbox a ha
      refine ⟨he.trans hed, hdM, sub_pos.mpr hed, trim_width he hed (hnorm a ha) ?_⟩
      unfold U at hu
      linarith only [hu]
  have hT : J * T'.card ≤ 4 * M ^ 2 := by
    apply trim_strip (Nat.pos_of_ne_zero hJ) T' Prod.snd
    · exact fun _ _ h => h
    · intro a ha
      obtain ⟨ha, hv⟩ := Finset.mem_filter.mp ha
      obtain ⟨he, hed, hdM⟩ := hbox a ha
      refine ⟨he.trans hed, hdM, he, trim_width he hed (hnorm a ha) ?_⟩
      unfold V at hv
      nlinarith only [hv, mul_nonneg (mul_nonneg (Int.natCast_nonneg J) he.le) (sub_nonneg.mpr hed.le)]
  rw [Finset.filter_or]
  calc
    J * (S ∪ T').card ≤ J * (S.card + T'.card) := Nat.mul_le_mul_left _ (Finset.card_union_le S T')
    _ = J * S.card + J * T'.card := Nat.mul_add ..
    _ ≤ 8 * M ^ 2 := by omega

variable (hJ : 0 < J) (f : Ang → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a ∈ A, |f a| ≤ B)
include hJ hB hf

/-- Zeroing the bad angles in a signed real average. The denominator remains `A.card`.
In particular the estimate also applies to the empty ensemble. -/
theorem trimCount_avg_sub_le :
    |avg A f - avg A (fun a =>
      if (M : ℤ) ^ 2 ≤ (J : ℤ) * U a ∧ (M : ℤ) ^ 2 ≤ (J : ℤ) * V a then f a else 0)| ≤
      8 * (M : ℝ) ^ 2 * B / ((J : ℝ) * A.card) := by
  classical
  let p (a : Ang) := (J : ℤ) * U a < (M : ℤ) ^ 2 ∨ (J : ℤ) * V a < (M : ℤ) ^ 2
  let S := A.filter p
  have hdiff : avg A f - avg A (fun a =>
      if (M : ℤ) ^ 2 ≤ (J : ℤ) * U a ∧ (M : ℤ) ^ 2 ≤ (J : ℤ) * V a then f a else 0) =
      (∑ a ∈ S, f a) / A.card := by
    simp only [avg, ← sub_div]
    congr 1
    apply sub_eq_iff_eq_add.mpr
    simpa only [S, p, Finset.sum_filter, not_or, not_lt] using
      (Finset.sum_filter_add_sum_filter_not A p f).symm
  have hsum : |∑ a ∈ S, f a| ≤ (S.card : ℝ) * B := by
    refine (Finset.abs_sum_le_sum_abs f S).trans ?_
    simpa only [nsmul_eq_mul] using S.sum_le_card_nsmul (fun a => |f a|) B
      (fun a ha => hf a (Finset.mem_filter.mp ha).1)
  have hc : (J : ℝ) * S.card ≤ 8 * (M : ℝ) ^ 2 := by
    exact_mod_cast trimCount_bad A M J hbox hnorm
  rw [hdiff, abs_div, abs_of_nonneg (a := (A.card : ℝ)) (Nat.cast_nonneg _), ← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine hsum.trans ((le_div_iff₀ (Nat.cast_pos.mpr hJ : 0 < (J : ℝ))).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right hc hB]

/-- With the inverse-density budget `M² ≤ H * A.card`, the signed cost is at most `8HB/J`. -/
theorem trimCount_avg_sub_le_of_density (H : ℕ) (hden : M ^ 2 ≤ H * A.card) :
    |avg A f - avg A (fun a =>
      if (M : ℤ) ^ 2 ≤ (J : ℤ) * U a ∧ (M : ℤ) ^ 2 ≤ (J : ℤ) * V a then f a else 0)| ≤
      8 * (H : ℝ) * B / (J : ℝ) := by
  refine (trimCount_avg_sub_le A M J hbox hnorm hJ f hB hf).trans ?_
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [Finset.card_empty, Nat.cast_zero, mul_zero, div_zero]
    positivity
  have hden' : (M : ℝ) ^ 2 ≤ (H : ℝ) * A.card := by exact_mod_cast hden
  rw [mul_comm (J : ℝ), ← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hA) : 0 < (A.card : ℝ))).mpr
  linarith only [mul_le_mul_of_nonneg_right hden' hB]

end E773

import Submission.TableFinite

/-! Lower tails of the weighted, offset table bits. -/

namespace VDW.TableProof

open Finset
open scoped BigOperators Classical

variable {α : Type} [Fintype α] {p : ℕ} [NeZero p]

/-- In the unit interval the exponential discount is at least half the weight. -/
private lemma discount {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    Real.exp (-y) ≤ 1 - y / 2 := by
  calc
    Real.exp (-y) = 1 / Real.exp y := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / (y + 1) := one_div_le_one_div_of_le (by linarith) (Real.add_one_le_exp y)
    _ ≤ _ := (div_le_iff₀ (by linarith : 0 < y + 1)).2 (by
      nlinarith [mul_nonneg hy (sub_nonneg.mpr hy')])

/-- No matter which offset and target bit are used, at least one symbol hits. -/
private lemma hit_symbol (hp : 2 ≤ p) (o c : Bool) :
    ∃ j : Fin p, Bool.xor o (flip j) = c := by
  let j₁ : Fin p := ⟨1, by omega⟩
  have hj₁ : j₁ ≠ 0 := by
    intro h
    simpa [j₁] using congrArg Fin.val h
  cases o <;> cases c
  · exact ⟨j₁, by simp [flip, hj₁]⟩
  · exact ⟨0, by simp [flip]⟩
  · exact ⟨0, by simp [flip]⟩
  · exact ⟨j₁, by simp [flip, hj₁]⟩

private lemma lower_coordinate (hp : 2 ≤ p) (o c : Bool) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (𝔼 j : Fin p, if Bool.xor o (flip j) = c then Real.exp (-y) else 1) ≤
      Real.exp (-(y / (2 * p))) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  obtain ⟨j₀, hj₀⟩ := hit_symbol hp o c
  have hle : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ ≤ 𝔼 j : Fin p, if j = j₀ then Real.exp (-y) else 1 := by
      apply expect_le_expect
      intro j _
      by_cases h : j = j₀
      · simp [h, hj₀]
      · simp only [if_neg h]
        split <;> first | exact hle | exact le_rfl
    _ = _ := expect_exception j₀ _
    _ ≤ (1 - y / 2 - 1 + p) / p := div_le_div_of_nonneg_right (by linarith [discount hy hy']) hp'.le
    _ = 1 - y / (2 * p) := by field_simp; ring
    _ ≤ _ := Real.one_sub_le_exp_neg _

private lemma lower_moment (hp : 2 ≤ p) {u : ℕ} (hu : 0 < u) (w : α → ℕ)
    (hw : ∀ x, w x ≤ u) (off : α → Bool) (c : Bool) :
    (𝔼 a : α → Fin p, Real.exp ((-1 / (u : ℝ)) * hits w (fun x ↦ Bool.xor (off x) (flip (a x))) c)) ≤
      Real.exp (-(total w : ℝ) / (2 * p * u)) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  rw [expect_exp_hits w (fun x j ↦ Bool.xor (off x) (flip j)) c]
  calc
    _ ≤ ∏ x, Real.exp (-(w x : ℝ) / (2 * p * u)) := by
      apply prod_le_prod
      · intro x _
        apply expect_nonneg
        intro j _
        split <;> positivity
      · intro x _
        have hy' : (w x : ℝ) / u ≤ 1 := (div_le_one hu').2 (by exact_mod_cast hw x)
        have h₁ : (-1 / (u : ℝ)) * w x = -((w x : ℝ) / u) := by ring
        have h₂ : -((w x : ℝ) / u / (2 * p)) = -(w x : ℝ) / (2 * p * u) := by ring
        simpa only [h₁, ← h₂] using lower_coordinate hp (off x) c (by positivity) hy'
    _ = _ := by rw [← Real.exp_sum, ← sum_div, sum_neg_distrib, total, Nat.cast_sum]

/-- One lower row and one target bit fail with at most the stated exponential probability. -/
lemma lower_loss (hp : 2 ≤ p) {mass u : ℕ} (hu : 0 < u) (w : α → ℕ)
    (hm : mass ≤ total w) (hw : ∀ x, w x ≤ u) (off : α → Bool) (c : Bool) :
    (𝔼 a : α → Fin p, loss (total w ≤ 4 * p * hits w (fun x ↦ Bool.xor (off x) (flip (a x))) c)) ≤
      Real.exp (-(mass : ℝ) / (4 * p * u)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  let H (a : α → Fin p) := hits w (fun x ↦ Bool.xor (off x) (flip (a x))) c
  calc
    _ ≤ Real.exp ((total w : ℝ) / (4 * p * u)) * (𝔼 a, Real.exp ((-1 / (u : ℝ)) * H a)) := by
      apply loss_le_exp_mean
      intro a ha
      change ¬ total w ≤ 4 * p * H a at ha
      have hh : (4 : ℝ) * p * H a ≤ total w := by exact_mod_cast (lt_of_not_ge ha).le
      field_simp
      linarith
    _ ≤ Real.exp ((total w : ℝ) / (4 * p * u)) * Real.exp (-(total w : ℝ) / (2 * p * u)) :=
      mul_le_mul_of_nonneg_left (lower_moment hp hu w hw off c) (Real.exp_nonneg _)
    _ = Real.exp (-(total w : ℝ) / (4 * p * u)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact neg_le_neg (by exact_mod_cast hm)

end VDW.TableProof

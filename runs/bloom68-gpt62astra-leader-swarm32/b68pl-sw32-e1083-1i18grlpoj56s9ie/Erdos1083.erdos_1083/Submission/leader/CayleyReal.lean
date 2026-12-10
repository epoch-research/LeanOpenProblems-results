import Submission.CayleyCenter

/-! # Orthogonal Cayley matrices at all regular parameter values -/
noncomputable section
open Matrix
open scoped Matrix
namespace Erdos1083.CayleyCenter
variable {d : ℕ} {F : Type} [Field F]

private theorem transpose_skew (u : Edge d → F) : (skew u)ᵀ = -skew u := Matrix.ext fun i j => by
    change skew u j i = -skew u i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [skew,h,h.asymm]
    · simp [skew]
    · simp [skew,h,h.asymm]

theorem cayley_facts_of_det (u : Edge d → F) (hdet0 : (1+skew u).det ≠ 0) :
    (1 + skew u) * cayley u = 1 - skew u ∧ (cayley u)ᵀ * cayley u = 1 ∧ (cayley u).det = 1 := by
  let X := 1 + skew u; let Y := 1 - skew u
  have hsk := transpose_skew u
  have hX : Xᵀ = Y := by simp [X,Y, hsk, sub_eq_add_neg]
  have hY : Yᵀ = X := by rw [← hX, Matrix.transpose_transpose]
  have hXY : X * Y = Y * X := by dsimp [X,Y]; noncomm_ring
  have hxDet : IsUnit X.det := isUnit_iff_ne_zero.mpr hdet0
  have hdet : Y.det = X.det := by rw [← hX, Matrix.det_transpose]
  have hyDet : IsUnit Y.det := hdet ▸ hxDet
  change X * (Y * X⁻¹) = Y ∧ (Y * X⁻¹)ᵀ * (Y * X⁻¹) = 1 ∧ (Y * X⁻¹).det = 1
  have hl : X * (Y * X⁻¹) = Y := by rw [←mul_assoc, hXY, mul_assoc, Matrix.mul_nonsing_inv _ hxDet, mul_one]
  refine ⟨hl, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hX, hY, mul_assoc, hl, Matrix.nonsing_inv_mul _ hyDet]
  · rw [Matrix.det_mul, hdet, ← Matrix.det_mul, Matrix.mul_nonsing_inv _ hxDet, Matrix.det_one]

theorem real_regular (u : Edge d → ℝ) : (1+skew u).det ≠ 0 := by
  intro h; obtain ⟨v,hv,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hz := Matrix.dotProduct_transpose_mulVec (skew u) v v
  rw [transpose_skew, Matrix.neg_mulVec,dotProduct_neg] at hz
  rw [Matrix.add_mulVec, Matrix.one_mulVec] at hm
  have he := congrArg (dotProduct v) hm
  rw [dotProduct_add,dotProduct_zero] at he
  exact hv (dotProduct_self_eq_zero.mp (by linarith))

theorem real_cayley_facts (u : Edge d → ℝ) :
    (1 + skew u) * cayley u = 1 - skew u ∧ (cayley u)ᵀ * cayley u = 1 ∧ (cayley u).det = 1 :=
  cayley_facts_of_det u (real_regular u)

end Erdos1083.CayleyCenter

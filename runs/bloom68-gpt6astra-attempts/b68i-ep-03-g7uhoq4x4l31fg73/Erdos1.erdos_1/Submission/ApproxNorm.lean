import Submission.ApproxCofactor

/-! A uniform lower bound for all integer row combinations of the perturbation. -/

open Matrix
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace DSSCounterexample.Approx

abbrev realVec {ι : Type*} (v : ι → ℤ) : ι → ℝ := fun i => (v i : ℝ)
abbrev realMat {ι κ : Type*} (B : Matrix ι κ ℤ) : Matrix ι κ ℝ := B.map (Int.castRingHom ℝ)

lemma real_vecMul {d e : ℕ} (v : Fin d → ℤ) (B : Matrix (Fin d) (Fin e) ℤ) :
    realVec (Matrix.vecMul v B) = Matrix.vecMul (realVec v) (realMat B) := by
  ext j
  exact (Int.castRingHom ℝ).map_vecMul B v j

lemma real_affine {d e : ℕ} (t : ℤ) (B F : Matrix (Fin d) (Fin e) ℤ) :
    realMat (t • B + F) = (t : ℝ) • realMat B + realMat F := by
  ext i j
  simp [realMat, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

lemma norm_augment_tail {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ) :
    ‖realVec (Matrix.vecMul v M)‖ ≤ ‖realVec (Matrix.vecMul v (augment M))‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h : (Matrix.vecMul v M) i = (Matrix.vecMul v (augment M)) i.succ := by
    simp [Matrix.vecMul, dotProduct, augment]
  rw [show realVec (Matrix.vecMul v M) i =
      realVec (Matrix.vecMul v (augment M)) i.succ by exact_mod_cast h]
  exact norm_le_pi_norm _ _

lemma norm_lower_two {d e : ℕ} (B : Matrix (Fin d) (Fin e) ℤ)
    (hav : NoSmallRow B) (v : Fin d → ℤ) (hv : v ≠ 0) :
    (2 : ℝ) ≤ ‖realVec (Matrix.vecMul v B)‖ := by
  have hn : ¬ Ternary (Matrix.vecMul v B) := fun h => hv (hav v h)
  simp only [Ternary, not_forall, not_le] at hn
  obtain ⟨i, hi⟩ := hn
  have hi' : (2 : ℤ) ≤ |(Matrix.vecMul v B) i| := by omega
  have hr : (2 : ℝ) ≤ ‖realVec (Matrix.vecMul v B) i‖ := by
    rw [Real.norm_eq_abs]
    exact_mod_cast hi'
  exact hr.trans (norm_le_pi_norm _ _)

lemma perturbation_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (F : Matrix (Fin d) (Fin (d+1)) ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Fin d → ℤ,
      ‖realVec (Matrix.vecMul v F)‖ ≤ C * ‖realVec (Matrix.vecMul v (augment M))‖ := by
  let G := LinearMap.toContinuousLinearMap
    ((realMat F).vecMulLinear.comp ((realMat M)⁻¹.vecMulLinear))
  have hdR : IsUnit (realMat M).det := by
    apply isUnit_iff_ne_zero.mpr
    have hmap := (Int.castRingHom ℝ).map_det M
    change (M.det : ℝ) = (realMat M).det at hmap
    rw [← hmap]
    exact_mod_cast hdet
  refine ⟨‖G‖, norm_nonneg _, fun v => ?_⟩
  have heq : G (realVec (Matrix.vecMul v M)) = realVec (Matrix.vecMul v F) := by
    change Matrix.vecMul (Matrix.vecMul (realVec (Matrix.vecMul v M)) (realMat M)⁻¹)
      (realMat F) = _
    rw [real_vecMul, Matrix.vecMul_vecMul (realVec v) (realMat M) (realMat M)⁻¹, Matrix.mul_nonsing_inv _ hdR,
      Matrix.vecMul_one, real_vecMul]
  rw [← heq]
  exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_augment_tail M v) (norm_nonneg _))

/-- The shift is independent of the integral row coefficient vector. -/
lemma uniform_minimum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (hav : NoSmallRow (augment M)) (F : Matrix (Fin d) (Fin (d+1)) ℤ) :
    ∃ C₀ : ℕ, ∀ (q : ℕ) (v : Fin d → ℤ), v ≠ 0 →
      2 * (q : ℝ) ≤ ‖realVec (Matrix.vecMul v
        (((q + C₀ : ℕ) : ℤ) • augment M + F))‖ := by
  obtain ⟨C, hC, hbound⟩ := perturbation_bound M hdet F
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt C
  refine ⟨C₀, fun q v hv => ?_⟩
  let x := realVec (Matrix.vecMul v (augment M))
  let y := realVec (Matrix.vecMul v F)
  have hx : 2 ≤ ‖x‖ := norm_lower_two _ hav v hv
  have hy : ‖y‖ ≤ C * ‖x‖ := hbound v
  have heq : realVec (Matrix.vecMul v (((q + C₀ : ℕ) : ℤ) • augment M + F)) =
      ((q : ℝ) + C₀) • x + y := by
    rw [real_vecMul, real_affine, Matrix.vecMul_add, Matrix.vecMul_smul,
      ← real_vecMul, ← real_vecMul]
    simp [x, y]
  rw [heq]
  have ht : 0 ≤ (q : ℝ) + C₀ := by positivity
  have htri := norm_add_le (((q : ℝ) + C₀) • x + y) (-y)
  simp only [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at htri
  have he := mul_nonneg (le_of_lt (sub_pos.mpr hC₀)) (norm_nonneg x)
  have hq := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ q by positivity)
  nlinarith

end DSSCounterexample.Approx

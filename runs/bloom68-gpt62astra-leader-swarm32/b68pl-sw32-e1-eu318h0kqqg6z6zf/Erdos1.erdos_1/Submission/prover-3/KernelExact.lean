import FormalConjecturesUtil

/-! # Integral points in a split column space -/

open Matrix
open scoped BigOperators

namespace Erdos1Construction

/-- An integral left inverse makes the column lattice saturated. The singular
augmented matrix certifies rational dependence, and its kernel is actually
cut out by the integral splitting. -/
theorem in_image_of_det_snoc_zero {d : ℕ} (M : Matrix (Fin (d+1)) (Fin d) ℤ)
    (R : Matrix (Fin d) (Fin (d+1)) ℤ) (hs : R * M = 1) (z : Fin (d+1) → ℤ)
    (hz : Matrix.det (fun i => Fin.snoc (M i) (z i)) = 0) :
    ∃ v : Fin d → ℤ, M.mulVec v = z := by
  classical
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let u : Fin d → ℤ := fun i => w i.castSucc
  let c := w (Fin.last d)
  have h0 : M.mulVec u + c • z = 0 := by
    ext i
    have hh := congrFun hw0 i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, u, c,
      mul_comm (z i)] using hh
  have h1 : u + c • R.mulVec z = 0 := by
    have hh := congrArg R.mulVec h0
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hs,
      Matrix.one_mulVec, Matrix.mulVec_zero] using hh
  have hc : c ≠ 0 := by
    intro hc
    have hu : u = 0 := by simpa [hc] using h1
    apply hw
    funext i
    induction i using Fin.lastCases with
    | last => exact hc
    | cast i => exact congrFun hu i
  refine ⟨R.mulVec z, ?_⟩
  have hu : u = -(c • R.mulVec z) := eq_neg_of_add_eq_zero_left h1
  rw [hu, Matrix.mulVec_neg, Matrix.mulVec_smul] at h0
  funext i
  have hh := congrFun h0 i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
  exact mul_left_cancel₀ hc (by linarith : c * (M.mulVec (R.mulVec z) i) = c * z i)

/-- A split sublattice of codimension one is precisely the kernel of any
nonzero integral normal. -/
theorem in_image_of_dot_zero {d : ℕ} (M : Matrix (Fin (d+1)) (Fin d) ℤ)
    (R : Matrix (Fin d) (Fin (d+1)) ℤ) (hs : R * M = 1) (a z : Fin (d+1) → ℤ)
    (ha : a ≠ 0) (ham : ∀ j, ∑ i, a i * M i j = 0) (hz : ∑ i, a i * z i = 0) :
    ∃ v : Fin d → ℤ, M.mulVec v = z := by
  apply in_image_of_det_snoc_zero M R hs z
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨a, ha, ?_⟩
  funext j
  induction j using Fin.lastCases with
  | last => simpa [Matrix.vecMul, dotProduct] using hz
  | cast j => simpa [Matrix.vecMul, dotProduct] using ham j

end Erdos1Construction

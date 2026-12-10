import FormalConjecturesUtil

/-! # Stability of admissibility after a strict dilation -/

namespace Erdos1.Transfer

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

/-- Entrywise approximations to a strict dilation of an admissible matrix with a
nonsingular top chart are eventually admissible, uniformly in the lattice vector. -/
theorem eventually_admissible {d : ℕ} (T : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (hdet : (T.submatrix Fin.castSucc id).det ≠ 0)
    (hT : ∀ z : Fin d → ℤ, z ≠ 0 → ∃ i, 1 ≤ |(T *ᵥ fun j => (z j : ℝ)) i|)
    (ρ : ℝ) (hρ : 1 < ρ) (B : ℕ → Matrix (Fin (d + 1)) (Fin d) ℝ)
    (hB : ∀ i j, Tendsto (fun n => B n i j) atTop (𝓝 ((ρ • T) i j))) :
    ∀ᶠ n in atTop, ∀ z : Fin d → ℤ, z ≠ 0 →
      ∃ i, 1 ≤ |(B n *ᵥ fun j => (z j : ℝ)) i| := by
  classical
  let A := T.submatrix Fin.castSucc id
  have hlim : Tendsto B atTop (𝓝 (ρ • T)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hB i)
  have herr : Tendsto (fun n => ‖ρ • T - B n‖ * ‖A⁻¹‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := ρ • T)).sub hlim).norm.mul_const ‖A⁻¹‖
  filter_upwards [herr.eventually_lt_const (sub_pos.mpr hρ)] with n hn
  intro z hz
  let x : Fin d → ℝ := fun j => (z j : ℝ)
  -- The top chart controls the size of x by the size of the unperturbed image.
  have htop : ‖A *ᵥ x‖ ≤ ‖T *ᵥ x‖ := pi_norm_comp_le (T *ᵥ x) Fin.castSucc
  have hx : ‖x‖ ≤ ‖A⁻¹‖ * ‖T *ᵥ x‖ := calc
    ‖x‖ = ‖A⁻¹ *ᵥ (A *ᵥ x)‖ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    _ ≤ ‖A⁻¹‖ * ‖A *ᵥ x‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left htop (norm_nonneg _)
  have he : ‖ρ • (T *ᵥ x) - B n *ᵥ x‖ ≤ (ρ - 1) * ‖T *ᵥ x‖ := calc
    _ = ‖(ρ • T - B n) *ᵥ x‖ := by rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    _ ≤ ‖ρ • T - B n‖ * ‖x‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ ‖ρ • T - B n‖ * (‖A⁻¹‖ * ‖T *ᵥ x‖) := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
  have hnorm := (norm_sub_norm_le (ρ • (T *ᵥ x)) (B n *ᵥ x)).trans he
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hρ)] at hnorm
  obtain ⟨i, hi⟩ := hT z hz
  have hTx : 1 ≤ ‖T *ᵥ x‖ := hi.trans (norm_le_pi_norm (T *ᵥ x) i)
  have hBn : 1 ≤ ‖B n *ᵥ x‖ := by linarith only [hnorm, hTx]
  obtain ⟨k, hk⟩ := (IsGreatest.pi_norm (B n *ᵥ x)).1
  exact ⟨k, hBn.trans_eq hk.symm⟩

end Erdos1.Transfer

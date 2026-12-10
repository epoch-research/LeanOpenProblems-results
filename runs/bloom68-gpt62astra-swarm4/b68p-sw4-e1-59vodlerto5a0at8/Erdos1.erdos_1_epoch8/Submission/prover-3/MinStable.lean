import FormalConjecturesUtil

/-! # Stability of the integer minimum under perturbation of a rational matrix -/

namespace Erdos1

open Filter
open scoped Matrix Topology BigOperators

/-- Near `c • F`, for `c > 1`, the open unit box still contains no image of a nonzero
integer vector. Only the fixed top chart of `F` needs to be inverted. -/
theorem minStable_nhds_smul {d : ℕ} (F : Matrix (Fin (d + 1)) (Fin d) ℚ)
    (hdet : (F.submatrix Fin.castSucc id).det ≠ 0)
    (hF : ∀ x : Fin d → ℤ, (∀ i, |(F *ᵥ (fun j => (x j : ℚ))) i| < 1) → x = 0)
    (c : ℚ) (hc : 1 < c) :
    ∀ᶠ A in 𝓝 (c • F), ∀ x : Fin d → ℤ,
      (∀ i, |(A *ᵥ (fun j => (x j : ℚ))) i| < 1) → x = 0 := by
  classical
  let T := F.submatrix Fin.castSucc id
  let E (A : Matrix (Fin (d + 1)) (Fin d) ℚ) := (c • F - A) * T⁻¹
  have hE : Continuous E := (continuous_const.sub continuous_id).matrix_mul continuous_const
  have hsmall : ∀ᶠ A in 𝓝 (c • F), ∀ i, (∑ j, |E A i j|) < c - 1 := by
    refine eventually_all.mpr fun i => ?_
    have hrow : Continuous (fun A => ∑ j, |E A i j|) :=
      continuous_finsetSum _ fun j _ => (hE.matrix_elem i j).abs
    exact (hrow.tendsto (c • F)).eventually_lt_const (by simpa [E] using sub_pos.mpr hc)
  filter_upwards [hsmall] with A hA x hx
  apply hF x
  let v : Fin d → ℚ := fun j => x j
  let y := F *ᵥ v
  change ∀ i, |(A *ᵥ v) i| < 1 at hx
  change ∀ i, |y i| < 1
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => |y i|
  have hET : E A * T = c • F - A := by
    dsimp only [E]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
  have herr : E A *ᵥ (T *ᵥ v) = c • y - A *ᵥ v := by
    rw [Matrix.mulVec_mulVec, hET, Matrix.sub_mulVec, Matrix.smul_mulVec]
  -- The top-chart coordinates are among the coordinates maximized by `k`.
  have hbound : |(E A *ᵥ (T *ᵥ v)) k| ≤ (c - 1) * |y k| := calc
    _ ≤ ∑ j, |E A k j * (T *ᵥ v) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |E A k j| * |y k| := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hk j.castSucc) (abs_nonneg _)
    _ = (∑ j, |E A k j|) * |y k| := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA k).le (abs_nonneg _)
  have hcancel : c * |y k| < (c - 1) * |y k| + 1 := calc
    c * |y k| = |c * y k| := by rw [abs_mul, abs_of_pos (zero_lt_one.trans hc)]
    _ = |(E A *ᵥ (T *ᵥ v)) k + (A *ᵥ v) k| := by simp [herr, smul_eq_mul]
    _ ≤ |(E A *ᵥ (T *ᵥ v)) k| + |(A *ᵥ v) k| := abs_add_le _ _
    _ < _ := add_lt_add_of_le_of_lt hbound (hx k)
  have hklt : |y k| < 1 := by linarith only [hcancel]
  exact fun i => (hk i).trans_lt hklt

/-- Sequence form of `minStable_nhds_smul`, in the entrywise topology on rational matrices. -/
theorem eventually_minStable {d : ℕ} (F : Matrix (Fin (d + 1)) (Fin d) ℚ)
    (hdet : (F.submatrix Fin.castSucc id).det ≠ 0)
    (hF : ∀ x : Fin d → ℤ, (∀ i, |(F *ᵥ (fun j => (x j : ℚ))) i| < 1) → x = 0)
    (c : ℚ) (hc : 1 < c) (G : ℕ → Matrix (Fin (d + 1)) (Fin d) ℚ)
    (hG : Tendsto G atTop (𝓝 (c • F))) :
    ∀ᶠ t in atTop, ∀ x : Fin d → ℤ,
      (∀ i, |((G t) *ᵥ (fun j => (x j : ℚ))) i| < 1) → x = 0 :=
  hG.eventually (minStable_nhds_smul F hdet hF c hc)

end Erdos1

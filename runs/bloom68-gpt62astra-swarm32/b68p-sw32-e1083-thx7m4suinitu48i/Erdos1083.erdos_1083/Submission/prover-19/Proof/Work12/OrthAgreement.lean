import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open Module Submodule

/-- The agreement subspace of distinct real linear isometries with equal determinant
has codimension at least two. -/
theorem LinearIsometryEquiv.finrank_ker_sub_add_two_le_of_det_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T U : E ≃ₗᵢ[ℝ] E) (hne : T ≠ U) (hdet : T.toLinearMap.det = U.toLinearMap.det) :
    finrank ℝ (LinearMap.ker (T.toLinearMap - U.toLinearMap)) + 2 ≤ finrank ℝ E := by
  let φ := U⁻¹ * T
  have hφ : φ ≠ 1 := fun h => hne (inv_mul_eq_one.mp h).symm
  have hd : φ.toLinearMap.det = 1 := by
    change LinearMap.det (U.symm.toLinearMap.comp T.toLinearMap) = 1
    rw [LinearMap.det_comp, hdet]
    exact U.toLinearEquiv.det_symm_mul_det
  let K := (ContinuousLinearMap.id ℝ E - φ).ker
  have hK : K = LinearMap.ker (T.toLinearMap - U.toLinearMap) := by
    ext x
    change x - U.symm (T x) = 0 ↔ T x - U x = 0
    rw [sub_eq_zero, sub_eq_zero, U.eq_symm_apply, eq_comm]
  rw [← hK, ← K.finrank_add_finrank_orthogonal, Nat.add_le_add_iff_left]
  by_contra! h
  obtain ⟨l, hl, he⟩ := φ.reflections_generate_dim_aux (by omega : finrank ℝ Kᗮ ≤ 1)
  cases l with
  | nil => exact hφ (by simpa using he)
  | cons v l =>
    obtain rfl : l = [] := by simpa using hl
    simp only [List.map_singleton, List.prod_singleton] at he
    rcases eq_or_ne v 0 with rfl | hv
    · apply hφ
      rw [he]
      ext x
      apply reflection_mem_subspace_eq_self
      simp
    · rw [he, det_reflection, orthogonal_orthogonal, finrank_span_singleton hv] at hd
      norm_num at hd

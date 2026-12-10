import FormalConjecturesUtil

/-! # Planar unit vectors with distinct subset sums -/

open scoped EuclideanGeometry

namespace Erdos104

/-- For any number of unit vectors, one can arrange that all subset sums are distinct. -/
theorem exists_unitLetters (m : ℕ) :
    ∃ u : Fin m → ℝ², (∀ i, ‖u i‖ = 1) ∧
      Function.Injective (fun s : Finset (Fin m) => ∑ i ∈ s, u i) := by
  -- The first coordinates encode binary digits with a common denominator.
  let x (i : Fin m) : ℝ := 2 ^ i.val / 2 ^ m
  let u (i : Fin m) : ℝ² := !₂[x i, Real.sqrt (1 - x i ^ 2)]
  refine ⟨u, ?_, ?_⟩
  · intro i
    have hx0 : 0 ≤ x i := by dsimp [x]; positivity
    have hx1 : x i ≤ 1 := by
      apply (div_le_one (by positivity : 0 < (2 : ℝ) ^ m)).mpr
      exact pow_le_pow_right₀ (by norm_num) i.isLt.le
    have hrad : 0 ≤ 1 - x i ^ 2 := sub_nonneg.mpr (pow_le_one₀ hx0 hx1)
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change x i ^ 2 + Real.sqrt (1 - x i ^ 2) ^ 2 = 1 ^ 2
    rw [Real.sq_sqrt hrad]
    ring
  · intro s t h
    have hproj := congrArg (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)) h
    simp only [map_sum] at hproj
    change ∑ i ∈ s, x i = ∑ i ∈ t, x i at hproj
    simp only [x, ← Finset.sum_div, div_left_inj' (by positivity : (2 : ℝ) ^ m ≠ 0)] at hproj
    apply Finset.map_injective Fin.valEmbedding
    apply Finset.geomSum_injective (le_refl 2)
    simp only [Finset.sum_map, Fin.valEmbedding_apply]
    exact_mod_cast hproj

end Erdos104

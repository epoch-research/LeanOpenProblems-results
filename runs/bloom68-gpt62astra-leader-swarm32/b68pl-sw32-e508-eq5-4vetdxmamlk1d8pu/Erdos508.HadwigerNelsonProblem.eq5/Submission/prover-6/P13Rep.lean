import Submission.P13Diff

/-! Translation action adapter for affine factorial-grid averages. -/
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Polynomial RealInnerProductSpace
namespace HN.Grid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma map_grid (T : E ≃ₗᵢ[ℝ] E) (n : ℕ) (f : ℚ → E) :
    T (grid n f) = grid n (fun t ↦ T (f t)) := by simp [grid,av,map_sum]

lemma eventual_rep_shift_bound (T : ℚ → E ≃ₗᵢ[ℝ] E)
    (hadd : ∀ i j x, T (i+j) x = T i (T j x)) (hzero : ∀ x, T 0 x = x)
    (b : E) (a c : ℚ) (ha : a ≠ 0) (s : ℚ) :
    ∀ᶠ n in atTop,
      ‖T s (grid n (fun t ↦ T (a*t+c) b)) - grid n (fun t ↦ T (a*t+c) b)‖ ≤
      (2 * ‖b‖ / |(a : ℝ)|) * ‖s‖ := by
  let f := fun t : ℚ ↦ T (a*t+c) b
  have hpos (u : ℚ) (hu : 0 ≤ u/a) : ∀ᶠ n in atTop,
      ‖T u (grid n f) - grid n f‖ ≤ (2 * ‖b‖ / |(a:ℝ)|)*‖u‖ := by
    have he (n : ℕ) : T u (grid n f) = grid n (fun t ↦ f (t+u/a)) := by
      rw [map_grid]; congr 1; funext t; simp only [f, ← hadd]; congr 2; field_simp; ring
    have := eventually_norm_grid_shift_le (u/a) hu f ‖b‖ (fun q ↦ by simp [f])
    filter_upwards [this] with n hn
    rw [he]; convert hn using 1
    have hp : 0 ≤ ((u:ℝ)/a) := by exact_mod_cast hu
    rw [Rat.cast_div, ← abs_of_nonneg hp, abs_div]
    rw [show ‖u‖ = |(u:ℝ)| by rw [← Rat.norm_cast_real, Real.norm_eq_abs]]; ring
  by_cases hp : 0 ≤ s / a
  · exact hpos s hp
  · have hneg : 0 ≤ (-s) / a := by rw [neg_div]; linarith
    filter_upwards [hpos (-s) hneg] with n hn
    have he : ‖T s (grid n f) - grid n f‖ = ‖T (-s) (grid n f) - grid n f‖ := by
      rw [← (T (-s)).norm_map (T s _ - grid n f), map_sub, ← hadd, neg_add_cancel, hzero, norm_sub_rev]
    simpa only [← he,norm_neg] using hn

lemma rep_covariance (T : ℚ → E ≃ₗᵢ[ℝ] E)
    (hadd : ∀ i j x, T (i+j) x = T i (T j x)) (hzero : ∀ x, T 0 x = x) (b : E)
    (i j : ℚ) : ⟪T i b,T j b⟫ = ⟪b,T (j-i) b⟫ := by
  rw [← (T (-i)).inner_map_map, ← hadd, ← hadd, neg_add_cancel, hzero, sub_eq_neg_add]

lemma inner_grid (x : E) (n : ℕ) (f : ℚ → E) :
    ⟪x,grid n f⟫ = grid n (fun t ↦ ⟪x,f t⟫) := by
  simp [grid,av,real_inner_smul_right,inner_sum]

end HN.Grid

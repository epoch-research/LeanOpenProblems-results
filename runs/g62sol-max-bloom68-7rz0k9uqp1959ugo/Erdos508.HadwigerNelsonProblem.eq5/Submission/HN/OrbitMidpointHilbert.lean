import Submission.HN.OrbitAverage

/-!
# Squaring a sum of commuting translations

The sum of translations has as adjoint the sum of inverse translations. The
operators commute, so their norms on each vector agree. Two applications of
Cauchy–Schwarz thus estimate a squared scalar coefficient by the norm of a
sum of vector translates indexed by ordered pairs. We express the adjoint by
its pairing identity, so no completeness assumption is needed.
-/

namespace HN.Orbit.Midpoint

open scoped InnerProductSpace

variable {A H ι : Type*} [AddCommGroup A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem translate_adjoint (ρ : Action A H) (a : A) (x y : H) :
    ⟪ρ.T a x, y⟫_ℝ = ⟪x, ρ.T (-a) y⟫_ℝ := by
  have h := (ρ.T a).inner_map_map x (ρ.T (-a) y)
  rwa [← ρ.add_apply, add_neg_cancel, ρ.zero_apply] at h

/-- A pair of vectors translated from the same vector has the displacement coefficient. -/
theorem inner_translate_sub (ρ : Action A H) (a b : A) (w : H) :
    ⟪ρ.T a w, ρ.T b w⟫_ℝ = ⟪ρ.T (a - b) w, w⟫_ℝ := by
  rw [real_inner_comm, translate_adjoint, ← ρ.add_apply, add_comm (-b) a, ← sub_eq_add_neg,
    real_inner_comm]

private def translationSum (ρ : Action A H) (s : Finset ι) (z : ι → A) : H →ₗ[ℝ] H :=
  ∑ j ∈ s, (ρ.T (z j)).toLinearEquiv.toLinearMap

@[simp] private theorem translationSum_apply (ρ : Action A H) (s : Finset ι) (z : ι → A) (x : H) :
    translationSum ρ s z x = ∑ j ∈ s, ρ.T (z j) x := by
  simp only [translationSum, LinearMap.sum_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]

/-- If all single translates have the same coefficient, its square is bounded
by the norm of the unnormalized sum of pair translates, with the indicated scaling. -/
theorem coefficient_sq_le_norm_pair_sum (ρ : Action A H) (s : Finset ι) (z : ι → A) (w : H)
    (h : ℝ) (hz : ∀ j ∈ s, ⟪ρ.T (z j) w, w⟫_ℝ = h) :
    ((s.card : ℝ) * h)^2 ≤ ‖w‖^3 * ‖∑ j ∈ s, ∑ k ∈ s, ρ.T (z j + z k) w‖ := by
  let S := translationSum ρ s z
  let S' := translationSum ρ s (fun j => -z j)
  have hadj (x y : H) : ⟪S x, y⟫_ℝ = ⟪x, S' y⟫_ℝ := by
    simp only [S, S', translationSum_apply, sum_inner, inner_sum, translate_adjoint]
  have hcomm (x : H) : S (S' x) = S' (S x) := by
    simp only [S, S', translationSum_apply, map_sum, ← ρ.add_apply]
    conv_rhs => rw [Finset.sum_comm]
    simp only [add_comm]
  have hnormal (x : H) : ‖S' x‖ = ‖S x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      _ = ⟪S' x, S' x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪S (S' x), x⟫_ℝ := (hadj _ _).symm
      _ = ⟪S' (S x), x⟫_ℝ := by rw [hcomm]
      _ = ⟪S x, S x⟫_ℝ := (real_inner_comm _ _).trans (hadj _ _).symm
      _ = _ := real_inner_self_eq_norm_sq _
  have hmean : ⟪S w, w⟫_ℝ = (s.card : ℝ) * h := by
    simp only [S, translationSum_apply, sum_inner]
    rw [Finset.sum_congr rfl hz, Finset.sum_const, nsmul_eq_mul]
  have h₁ : ((s.card : ℝ) * h)^2 ≤ ‖S w‖^2 * ‖w‖^2 := by
    simpa only [real_inner_self_eq_norm_sq, ← pow_two, hmean] using real_inner_mul_inner_self_le (S w) w
  have h₂ : ‖S w‖^2 ≤ ‖w‖ * ‖S (S w)‖ := calc
    _ = ⟪S w, S w⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪w, S' (S w)⟫_ℝ := hadj _ _
    _ ≤ ‖w‖ * ‖S' (S w)‖ := real_inner_le_norm _ _
    _ = _ := by rw [hnormal]
  have hpair : S (S w) = ∑ j ∈ s, ∑ k ∈ s, ρ.T (z j + z k) w := by
    simp only [S, translationSum_apply, map_sum, ← ρ.add_apply]
    exact Finset.sum_comm
  calc
    _ ≤ ‖S w‖^2 * ‖w‖^2 := h₁
    _ ≤ (‖w‖ * ‖S (S w)‖) * ‖w‖^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by rw [hpair]; ring

end HN.Orbit.Midpoint

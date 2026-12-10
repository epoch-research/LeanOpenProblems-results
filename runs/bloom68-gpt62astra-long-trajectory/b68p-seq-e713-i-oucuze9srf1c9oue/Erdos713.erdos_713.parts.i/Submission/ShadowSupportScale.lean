import Submission.ShadowPaths

/-! Turn a fixed lower bound on the cube-root scale into an ambient order cutoff. -/

namespace Shadow713.Support
noncomputable section

/-- The scale uses the ambient order, including any unoccupied labels. -/
def scale (n : ℕ) : ℝ := (n : ℝ)^(1/3 : ℝ)
theorem scale_nonneg (n : ℕ) : 0 ≤ scale n := Real.rpow_nonneg (by positivity) _
theorem scale_cube (n : ℕ) : (scale n)^3 = n := by
  rw [← Real.rpow_natCast (scale n) 3]; unfold scale; rw [← Real.rpow_mul (by positivity)]; norm_num

theorem scale_large (B : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, B ≤ scale n := by
  obtain ⟨m,hm⟩ := exists_nat_gt B
  refine ⟨m^3,fun n hn ↦ hm.le.trans ?_⟩
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (scale_nonneg n)
  rw [scale_cube]; exact_mod_cast hn

end
end Shadow713.Support

import Submission.E101.Topology.RadialTransport
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Binomial growth of unipotent powers

Rescale by the top *active* power on this vector, not the nilpotence
index of the entire space. This preserves the sign of the leading vector.
-/
namespace E101.Radial
open Filter Finset Asymptotics Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The forward-difference operator. Our unipotence hypothesis is just
`IsNilpotent (delta E)`. -/
def delta (E : V ≃ₗ[ℝ] V) : Module.End ℝ V := E.toLinearMap - 1

@[simp] theorem delta_apply (E : V ≃ₗ[ℝ] V) (v : V) : delta E v = E v - v := rfl

/-- Exact Newton expansion on vectors, before any radial normalization. -/
theorem pow_binomial (E : V ≃ₗ[ℝ] V) (v : V) (n : ℕ) :
    (E ^ n) v = ∑ j ∈ range (n+1), (n.choose j : ℝ) • (delta E ^ j) v := by
  calc (E ^ n) v = (E.toLinearMap ^ n) v := by rw [LinearEquiv.pow_apply, Module.End.pow_apply]; rfl
    _ = ((delta E + 1) ^ n) v := by simp [delta]
    _ = _ := by
      rw [(Commute.one_right _).add_pow]
      simp only [one_pow, mul_one, LinearMap.sum_apply, Module.End.mul_apply, Module.End.natCast_apply,
        map_nsmul, Nat.cast_smul_eq_nsmul]

/-- Once a difference vanishes, all subsequent differences vanish too. -/
theorem pow_apply_zero_of_le (D : Module.End ℝ V) {k j : ℕ} (h : k ≤ j) {v : V}
    (hk : (D ^ k) v = 0) : (D ^ j) v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, pow_add, Module.End.mul_apply, hk, map_zero]

theorem pow_binomial_truncated (E : V ≃ₗ[ℝ] V) (v : V) {k : ℕ} (hk : (delta E ^ (k+1)) v = 0)
    (n : ℕ) : (E ^ n) v = ∑ j ∈ range (k+1), (n.choose j : ℝ) • (delta E ^ j) v := by
  rw [pow_binomial]
  rcases le_total (n+1) (k+1) with h | h
  · apply sum_subset (range_mono h); intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (by simpa using hj : n < j)]
  · symm; apply sum_subset (range_mono h); intro j _ hj
    simp [pow_apply_zero_of_le (delta E) (by simpa using hj : k+1 ≤ j) hk]

private theorem choose_rescaled (j k : ℕ) (hj : j ≤ k) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ k)⁻¹ * (n.choose j : ℝ)) atTop
      (𝓝 (if j = k then (j.factorial : ℝ)⁻¹ else 0)) := by
  simp_rw [← div_eq_inv_mul]
  apply ((isEquivalent_choose j).div (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ)^k))).tendsto_nhds_iff.mpr
  change Tendsto (fun n : ℕ => (n : ℝ)^j / (j.factorial : ℝ) / (n : ℝ)^k) _ _
  simp_rw [div_right_comm _ (j.factorial : ℝ)]
  rcases hj.eq_or_lt with rfl | hj
  · rw [if_pos rfl]; apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [(pow_ne_zero j (Nat.cast_ne_zero.mpr hn.ne') : (n : ℝ)^j ≠ 0)]
  · rw [if_neg hj.ne]
    simpa only [Function.comp_apply, zero_div] using ((tendsto_pow_div_pow_atTop_zero hj (𝕜 := ℝ)).comp
      tendsto_natCast_atTop_atTop).div_const (j.factorial : ℝ)

/-- The leading term of the binomial orbit. In particular a nonconstant
finite orbit has polynomial divergence, not merely an unbounded subsequence. -/
theorem tendsto_rescaled_pow (E : V ≃ₗ[ℝ] V) (v : V) {k : ℕ} (hk : (delta E ^ (k+1)) v = 0) :
    Tendsto (fun n : ℕ => ((n : ℝ)^k)⁻¹ • (E^n) v) atTop (𝓝 ((k.factorial : ℝ)⁻¹ • (delta E ^ k) v)) := by
  have h := tendsto_finsetSum (range (k+1)) (fun j hj =>
    (choose_rescaled j k (Nat.le_of_lt_succ (mem_range.mp hj))).smul_const ((delta E ^ j) v))
  simp only [ite_smul, zero_smul] at h
  simpa only [pow_binomial_truncated E v hk, Finset.smul_sum, smul_smul, sum_ite_eq', mem_range,
    Nat.lt_succ_self, if_true] using h

end
end E101.Radial

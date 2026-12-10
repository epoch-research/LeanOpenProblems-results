import Submission.HN.ArchProjectAvg

open MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace HNFormal.O0

theorem triSite_injective (x : K) (n : ℕ) : Function.Injective (triSite x n) := by
  intro j l h
  have hn : n ≠ 0 := (Nat.zero_lt_of_lt j.isLt).ne'
  have hd : (n:K)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
  have h' := (div_left_inj' hd).mp (add_left_cancel h)
  exact Fin.ext (Nat.succ.inj (Nat.cast_injective (R := K) h'))

theorem dist_triSite_le (x : K) (n : ℕ) (j : Fin n) :
    dist (triSite x n j : ℂ) (x : ℂ) ≤ (n:ℝ)⁻¹ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj : ((j.val+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast j.isLt
  simp only [triSite, IntermediateField.coe_add, IntermediateField.coe_div,
    IntermediateField.coe_pow, dist_eq_norm, add_sub_cancel_left, norm_div, norm_pow]
  change ‖((j.val+1 : ℕ):ℂ)‖ / ‖(n:ℂ)‖^2 ≤ _
  rw [Complex.norm_natCast, Complex.norm_natCast]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  rwa [sq, inv_mul_cancel_left₀ hn.ne']

/-- The rows shrink uniformly into every physical neighborhood of the base site. -/
theorem tendsto_triAvg_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) (x : K) (hF : ContinuousAt F (x:ℂ)) :
    Tendsto (triAvg (fun a : K ↦ F a) x) atTop (𝓝 (F x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hF (ε/2) (half_pos hε)
  filter_upwards [(tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ,
      eventually_gt_atTop 0] with n hn hn₀
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  let G (j : Fin n) := F (triSite x n j) - F x
  have hG (j : Fin n) : ‖G j‖ ≤ ε/2 := by
    simpa only [G, ← dist_eq_norm] using (h ((dist_triSite_le x n j).trans_lt hn)).le
  have hsum : ‖∑ j, G j‖ ≤ (n:ℝ) * (ε/2) := by
    simpa using norm_sum_le_of_le Finset.univ (fun j _ ↦ hG j)
  have heq : triAvg (fun a : K ↦ F a) x n - F x = (n:ℝ)⁻¹ • ∑ j, G j := by
    simp only [triAvg, G, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul,
      inv_mul_cancel₀ hn', one_smul]
  rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (n:ℝ)⁻¹ * ((n:ℝ) * (ε/2)) := by gcongr
       _ = ε/2 := inv_mul_cancel_left₀ hn' _
       _ < ε := half_lt_self hε

/-- Exact norm identity for the residual array, including the empty row and zero mass. -/
theorem triAvg_norm_sq_of_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] (R : K → E) (m : ℝ)
    (hR : ∀ a b, inner ℂ (R a) (R b) = if a=b then (m:ℂ) else 0)
    (x : K) (n : ℕ) : ‖triAvg R x n‖^2 = m/(n:ℝ) := by
  classical
  let S := ∑ j : Fin n, R (triSite x n j)
  have hi : inner ℂ S S = (n:ℂ) * (m:ℂ) := by
    simp only [S, sum_inner, inner_sum, hR, (triSite_injective x n).eq_iff]
    simp
  have hs : ‖S‖^2 = (n:ℝ) * m := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hi]
    change ((n:ℂ)*(m:ℂ)).re = _
    simp
  change ‖(n:ℝ)⁻¹ • S‖^2 = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hs]
  by_cases hn : (n:ℝ) = 0
  · simp [hn]
  · field_simp

lemma tendsto_triAvg_of_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] (R : K → E) (m : ℝ)
    (hR : ∀ a b, inner ℂ (R a) (R b) = if a=b then (m:ℂ) else 0) (x : K) :
    Tendsto (triAvg R x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (tendsto_const_div_atTop_nhds_zero_nat m).sqrt
  simpa only [← triAvg_norm_sq_of_gram R m hR x, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht

end HNFormal.O0

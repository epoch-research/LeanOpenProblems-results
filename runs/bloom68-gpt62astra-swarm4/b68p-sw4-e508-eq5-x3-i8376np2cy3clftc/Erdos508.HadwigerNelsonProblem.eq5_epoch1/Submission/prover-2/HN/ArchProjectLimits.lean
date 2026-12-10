import Submission.HN.ArchProjectArray
import Submission.HN.ArchProjectBranch

open MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section
namespace HNFormal.ArchProject.BranchData
open O0

variable {μ : Measure (Bochner.Dual K)} [IsFiniteMeasure μ] (P : BranchData μ)

lemma residual_norm_sq (x : K) (n : ℕ) :
    ‖triAvg P.residualVector x n‖ ^ 2 = μ.real P.residual / n :=
  triAvg_norm_sq_of_gram _ _ P.inner_residual x n

lemma residual_norm_sq_le (x : K) (n : ℕ) :
    ‖triAvg P.residualVector x n‖ ^ 2 ≤ μ.real univ / n := by
  rw [P.residual_norm_sq]
  exact div_le_div_of_nonneg_right (measureReal_mono (μ := μ) (subset_univ _) (measure_ne_top _ _))
    (Nat.cast_nonneg _)

theorem tendsto_triAvg_phase (x : K) :
    Tendsto (triAvg (Bochner.phaseLp 2 μ) x) atTop (𝓝 (P.ordinary x)) := by
  have hO := tendsto_triAvg_continuous P.ordinary x P.continuous_ordinary.continuousAt
  have hR := tendsto_triAvg_of_gram _ _ P.inner_residual x
  change Tendsto (fun n ↦ triAvg (Bochner.phaseLp 2 μ) x n) _ _
  simpa only [triAvg, P.phaseLp_split, Finset.sum_add_distrib, smul_add, add_zero] using hO.add hR

variable {k : ℕ} {ν : Measure (Coloring k)} [IsFiniteMeasure ν]

/-- Conditional analytic output: the isometric image of the ordinary extension
is recovered by actual site averages, and keeps the zero coefficient on unit edges. -/
theorem field_spec (h : InvariantProperLaw ν) (i : Fin k)
    (V : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν) (hV : ∀ a, V (Bochner.phaseLp 2 μ a) = siteVector ℂ ν i a) :
    Continuous (fun z ↦ V (P.ordinary z)) ∧
    (∀ x : K, Tendsto (avgSite ν i x) atTop (𝓝 (V (P.ordinary x)))) ∧
    (∀ x u : K, ‖u‖ = 1 → inner ℂ (V (P.ordinary x)) (V (P.ordinary ((x+u : K):ℂ))) = 0) := by
  refine ⟨V.continuous.comp P.continuous_ordinary, fun x ↦ ?_, fun x u hu ↦ ?_⟩
  · let L := V.toContinuousLinearMap.restrictScalars ℝ
    have hL (a : K) : L (Bochner.phaseLp 2 μ a) = siteVector ℂ ν i a := hV a
    have ht := (L.continuous.tendsto _).comp (P.tendsto_triAvg_phase x)
    change Tendsto (fun n ↦ avgSite ν i x n) atTop (𝓝 (L (P.ordinary x)))
    simpa only [Function.comp_def, triAvg, avgSite, map_smul, map_sum, hL] using ht
  · have hd : dist x (x+u) = 1 := by simpa [dist_eq_norm] using hu
    have hne : x ≠ x+u := fun he ↦ zero_ne_one (by simpa only [← he, dist_self] using hd)
    rw [V.inner_map_map, P.inner_ordinary_of_ne hne,
      ← V.inner_map_map (Bochner.phaseLp 2 μ x) (Bochner.phaseLp 2 μ (x+u)), hV, hV]
    exact inner_siteVector_unit ℂ ν h i x (x+u) hd

end HNFormal.ArchProject.BranchData

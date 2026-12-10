import Submission.HNWork.ClassificationMarginals
import Submission.HNWork.JoinTest

/-! # Closure of the projected sectors (§3)

The error estimate for subtraction is on the original label space: it uses no
invariance of a joining or of the event that violates closure. For division by
positive integers we use preservation of Gaussian Haar under the dual map. -/
noncomputable section
open Set MeasureTheory Filter Function Topology
open scoped ENNReal
namespace HNWork.Classification
open HNWork.Stationary HNWork.Dual HNWork.GaussianTower HNWork.Micro

variable {μ : Measure YΩ} [IsFiniteMeasure μ]

private theorem sub_error (hμ : RotationInvariant μ) (s t : Ω) {ε : ℝ≥0∞} (hε : 0 < ε) :
    μ ((event μ s ∩ event μ t) \ event μ (s-t)) ≤ ε + ε + μ univ * ε := by
  obtain ⟨A,D,C,hA,hD,hC,ha,hd,hc,hsub⟩ := GD.exists_joinTest _ _
    (small_onLaw hμ s) (small_onLaw hμ t) hε hε
  let E := P s ⁻¹' Aᶜ ∩ event μ s
  let F := P t ⁻¹' Dᶜ ∩ event μ t
  let G := P (s-t) ⁻¹' C ∩ (event μ (s-t))ᶜ
  have hcover : (event μ s ∩ event μ t) \ event μ (s-t) ⊆ (E ∪ F) ∪ G := by
    rintro x ⟨⟨hs,ht⟩,hn⟩
    by_cases h₁ : P s x ∈ A
    · by_cases h₂ : P t x ∈ D
      · exact Or.inr ⟨by simpa only [mem_preimage, P_sub] using hsub _ h₁ _ h₂, hn⟩
      · exact Or.inl (Or.inr ⟨h₂,ht⟩)
    · exact Or.inl (Or.inl ⟨h₁,hs⟩)
  have he : μ E ≤ ε := by
    simpa only [E, onLaw, Measure.map_apply (continuous_P s).measurable hA.compl,
      Measure.restrict_apply ((continuous_P s).measurable hA.compl)] using ha.le
  have hf : μ F ≤ ε := by
    simpa only [F, onLaw, Measure.map_apply (continuous_P t).measurable hD.compl,
      Measure.restrict_apply ((continuous_P t).measurable hD.compl)] using hd.le
  have hg : μ G ≤ μ univ * ε := calc
    _ = (μ.restrict (event μ (s-t))ᶜ).map (P (s-t)) C := by
      rw [Measure.map_apply (continuous_P _).measurable hC.measurableSet,
        Measure.restrict_apply ((continuous_P _).measurable hC.measurableSet)]
    _ = μ (event μ (s-t))ᶜ * haar B C := by rw [offLaw_eq hμ, Measure.smul_apply, smul_eq_mul]
    _ ≤ _ := mul_le_mul' (measure_mono (subset_univ _)) hc.le
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add he hf)) hg))

theorem event_sub_ae (hμ : RotationInvariant μ) (s t : Ω) :
    (event μ s ∩ event μ t : Set YΩ) ≤ᵐ[μ] event μ (s-t) := by
  apply ae_le_set.mpr; apply le_zero_iff.mp
  let r (n : ℕ) := ((2 : ℝ≥0∞)⁻¹)^n
  have hr : Tendsto r atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one
  have hlim : Tendsto (fun n ↦ r n + r n + μ univ * r n) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hr.add hr).add
      (ENNReal.Tendsto.const_mul hr (Or.inr (measure_ne_top μ univ)))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦ sub_error hμ s t
    (pos_iff_ne_zero.mpr (pow_ne_zero n (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)))

private abbrev timesNat (n : ℕ) : B →+ B := AddMonoidHom.mulLeft (n : B)

private theorem haar_timesNat {n : ℕ} (hn : n ≠ 0) :
    (haar B).map (precomp (timesNat n)) = haar B := by
  apply (measurePreserving_precomp _ _ ?_).map_eq; intro z
  by_cases hz : z = 0
  · simp [hz]
  · change coeff (haar B) ((n:B)*z) = coeff (haar B) z
    rw [coeff_haar_eq_zero_of_exists (exists_e_ne_one (mul_ne_zero (Nat.cast_ne_zero.mpr hn) hz)),
      coeff_haar_eq_zero_of_exists (exists_e_ne_one hz)]

private theorem P_nsmul (n : ℕ) (t : Ω) : ⇑(P (n • t)) = precomp (timesNat n) ∘ P t := by
  funext x; apply Subtype.ext; funext z
  change x.val ((n • t) * asΩ z) = x.val (t * asΩ ((n:B)*z))
  rw [nsmul_eq_mul, map_mul, map_natCast]; ring_nf

/-- Reverse inclusion for integer multiples. On the complementary sector the
multiple still has a Haar marginal, hence misses the Haar-null graph. -/
theorem event_of_nsmul_ae (hμ : RotationInvariant μ) {n : ℕ} (hn : n ≠ 0) (t : Ω) :
    event μ (n • t) ≤ᵐ[μ] event μ t := by
  let S := GD.atomGraph (marginal μ (n • t))
  have hS : MeasurableSet S := GD.measurableSet_atomGraph _
  have h0 : haar B S = 0 := GD.haar_null_of_injOn_P hS (GD.injOn_atomGraph _)
  have hm : (μ.restrict (event μ t)ᶜ).map (P (n • t)) = μ (event μ t)ᶜ • haar B := by
    rw [P_nsmul, ← Measure.map_map (continuous_precomp _).measurable (continuous_P _).measurable,
      offLaw_eq hμ, Measure.map_smul, haar_timesNat hn]
  apply ae_le_set.mpr
  calc
    _ = (μ.restrict (event μ t)ᶜ).map (P (n • t)) S := by
      rw [Measure.map_apply (continuous_P _).measurable hS,
        Measure.restrict_apply ((continuous_P _).measurable hS)]; rfl
    _ = 0 := by rw [hm, Measure.smul_apply, smul_eq_mul, h0, mul_zero]

end HNWork.Classification

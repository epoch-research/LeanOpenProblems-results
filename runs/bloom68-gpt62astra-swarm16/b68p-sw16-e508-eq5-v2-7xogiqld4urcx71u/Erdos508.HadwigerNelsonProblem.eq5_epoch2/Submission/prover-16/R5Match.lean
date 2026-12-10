import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Submission.HNSumNull

namespace R5Match

open Filter MeasureTheory Set
open scoped Topology symmDiff

variable {E ι κ : Type*} [Finite ι] [Finite κ] [MeasurableSpace Circle] [BorelSpace Circle]
  (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  (P : Circle → Set κ) (hP : ∀ k, NullMeasurableSet {t | k ∈ P t} μ)
  {l : Filter E} (v : ι → Circle) (s : ι → E → Circle) (hs : ∀ i, Tendsto (s i) l (𝓝 (v i)))

include hP hs

/-- For all sufficiently close perturbations, a positive measure of common rotations preserves
all the profiles simultaneously. -/
theorem eventually_positive_agreement :
    ∀ᶠ e in l, 0 < μ {t : Circle | ∀ i, P (t * s i e) = P (t * v i)} := by
  classical
  let := Fintype.ofFinite (ι × κ)
  let A (k : κ) := {t | k ∈ P t}
  let D (e : E) (j : ι × κ) :=
    (ContinuousMap.mulRight (s j.1 e) ⁻¹' A j.2) ∆ (ContinuousMap.mulRight (v j.1) ⁻¹' A j.2)
  have hrot : Continuous (ContinuousMap.mulRight : Circle → C(Circle, Circle)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.mul continuous_fst)
  have hD (j : ι × κ) : Tendsto (fun e ↦ μ (D e j)) l (𝓝 0) :=
    tendsto_measure_symmDiff_preimage_nhds_zero ((hrot.tendsto _).comp (hs j.1))
      (.of_forall fun e ↦ measurePreserving_mul_right μ (s j.1 e))
      (measurePreserving_mul_right μ (v j.1)) (hP j.2) (measure_ne_top _ _)
  have hsum : Tendsto (fun e ↦ ∑ j, μ (D e j)) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ ↦ hD j)
  filter_upwards [hsum.eventually_lt_const zero_lt_one] with e he
  let G := {t : Circle | ∀ i, P (t * s i e) = P (t * v i)}
  have hsub : Gᶜ ⊆ ⋃ j, D e j := by
    intro t ht
    obtain ⟨i, hi⟩ := not_forall.mp ht
    obtain ⟨k, hk⟩ := symmDiff_nonempty.mpr hi
    exact mem_iUnion.mpr ⟨(i, k), hk⟩
  have hbad : μ Gᶜ < 1 :=
    ((measure_mono hsub).trans (measure_iUnion_fintype_le μ (D e))).trans_lt he
  change 0 < μ G
  exact pos_iff_ne_zero.mpr fun h0 ↦ hbad.not_ge (by
    simpa [h0] using measure_univ_le_add_compl (μ := μ) G)

/-- The common rotation can satisfy any a.e. side condition, even one chosen after `e`. -/
theorem eventually_exists_agreement_of_ae :
    ∀ᶠ e in l, ∀ Q : Circle → Prop, (∀ᵐ t ∂μ, Q t) →
      ∃ t, (∀ i, P (t * s i e) = P (t * v i)) ∧ Q t := by
  filter_upwards [eventually_positive_agreement μ P hP v s hs] with e he Q hQ
  exact ((frequently_ae_iff.mpr he.ne').and_eventually hQ).exists

end R5Match

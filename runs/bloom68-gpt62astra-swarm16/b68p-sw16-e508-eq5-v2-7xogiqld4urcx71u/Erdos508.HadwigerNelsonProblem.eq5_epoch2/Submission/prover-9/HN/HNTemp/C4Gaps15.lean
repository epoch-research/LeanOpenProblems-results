import Submission.HN.HNTemp.SelfGap15
import Submission.HN11.SupportGap
import Submission.HN.R16ExactMask

/-! # Support hypotheses for the quadrilateral word obstruction

The fifth color is forced product-a.e. on the positive parts of the two limit doublets.
The use of restricted measures here agrees with the actual conclusion of `HNC4Weak.Limit.fifth`.
-/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ENNReal
namespace HNSelf15

variable [MeasurableSpace Circle] [BorelSpace Circle] {μ : Measure Circle}
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- The two positive doublet masks each have closed support disjoint from its 60-degree
rotate. The first closed support also avoids the antipode of the second support. -/
theorem three_gaps {A B : Set Circle} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hap : 0 < μ A) (hbp : 0 < μ B) {κ : Type*} {c : ℂ → κ} {x : ℂ} {i : κ}
    (hp : ∀ z w, ‖z-w‖ = 1 → c z ≠ c w)
    (hs : ∀ᵐ p ∂(μ.restrict A).prod (μ.restrict B), c (x+R16Mask.rimSum p) = i)
    {r : ℝ} (hr : 0 < r) (hh : ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ i) :
    (∀ a ∈ (μ.restrict A).support, R16Mask.R*a ∉ (μ.restrict A).support) ∧
    (∀ b ∈ (μ.restrict B).support, R16Mask.R*b ∉ (μ.restrict B).support) ∧
      ∀ a ∈ (μ.restrict A).support, -a ∉ (μ.restrict B).support := by
  rw [Measure.prod_restrict, ae_restrict_iff'₀ (hA.prod hB)] at hs
  have hAB : ∀ᵐ p ∂μ.prod μ, p.1∈A → p.2∈B → c (x+R16Mask.rimSum p) = i :=
    hs.mono fun p h a b ↦ h ⟨a,b⟩
  have hBA : ∀ᵐ p ∂μ.prod μ, p.1∈B → p.2∈A → c (x+R16Mask.rimSum p) = i := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hAB] with p h b a
    simpa only [R16Mask.rimSum, Prod.snd_swap, Prod.fst_swap, add_comm (p.2:ℂ)] using h a b
  refine ⟨fun a ha h ↦ circle_separation (by positivity) measurableSet_Ioc (R16Mask.exp_mp μ)
    hA hB hbp hp hAB ha h (norm_self_sub_rot _),
    fun b hb h ↦ circle_separation (by positivity) measurableSet_Ioc (R16Mask.exp_mp μ)
    hB hA hap hp hBA hb h (norm_self_sub_rot _), ?_⟩
  refine HN11.C4.circle_neg_notMem_support hr ?_ hh ?_
  · rw [Measure.prod_restrict, ae_restrict_iff'₀ (hA.prod hB)]
    simpa only [HN11.C4.circleSum,HN11.C4.sumAt,R16Mask.rimSum,add_assoc] using hs
  · have hac := (measurePreserving_add_left volume x).quasiMeasurePreserving.comp (R16Mask.rimSum_ac μ)
    have hco : HN11.C4.circleSum x = ((fun z : ℂ ↦ x+z) ∘ R16Mask.rimSum) := by
      ext p; simp only [Function.comp_apply,HN11.C4.circleSum,HN11.C4.sumAt,R16Mask.rimSum,add_assoc]
    rw [hco, Measure.prod_restrict]
    exact (hac.mono_left Measure.absolutelyContinuous_restrict).absolutelyContinuous

end HNSelf15

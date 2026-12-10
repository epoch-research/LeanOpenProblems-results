import Submission.E101.Stationary.SceneryWindow
import Submission.E101.Stationary.SceneryCompact

/-! # Reading conditionals from all rational rectangle mixtures -/
namespace E101.Stationary.Scenery
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set MeasurableSpace
open scoped ENNReal ProbabilityTheory
noncomputable section

private def axisSets : Set (Set ℝ) := {S | ∃ i j : ℚ, (i:ℝ) < j ∧ Ico (i:ℝ) (j:ℝ) = S}
private theorem axis_gen : MeasurableSpace.generateFrom axisSets = (inferInstance : MeasurableSpace ℝ) := by
  have h := (Rat.denseRange_cast (𝕜 := ℝ)).borel_eq_generateFrom_Ico_mem
  simpa only [axisSets, exists_range_iff, Real.measurableSpace] using h.symm

private def axisSpan : (volume : Measure ℝ).FiniteSpanningSetsIn axisSets where
  set n := Ico (-(n:ℝ)-1) ((n:ℝ)+1)
  set_mem n := ⟨-(n:ℚ)-1, (n:ℚ)+1, by push_cast; linarith, by push_cast; rfl⟩
  finite n := by rw [Real.volume_Ico]; finiteness
  spanning := by
    apply eq_univ_of_forall; intro x
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n, by constructor <;> linarith [le_abs_self x, neg_le_abs x]⟩

/-- Lebesgue-locally finite measures agreeing on the half-open rational
rectangles agree on the plane. Negative coordinates are included in the cover. -/
theorem ext_windows {m n : Measure Plane} (hm : ∀ W : Window, m W.region < ∞)
    (he : ∀ W : Window, m W.region = n W.region) : m = n := by
  let C := image2 (fun x y : Set ℝ => x ×ˢ y) axisSets axisSets
  have box {s : Set Plane} (hs : s ∈ C) : ∃ W : Window, W.region = s := by
    rcases hs with ⟨_, ⟨i,j,hij,rfl⟩, _, ⟨a,b,hab,rfl⟩, rfl⟩
    exact ⟨(⟨(i,j), by exact_mod_cast hij⟩,⟨(a,b), by exact_mod_cast hab⟩),rfl⟩
  let B := axisSpan.prod axisSpan
  let B' : m.FiniteSpanningSetsIn C := { set := B.set, set_mem := B.set_mem, spanning := B.spanning,
                                          finite := fun i => by obtain ⟨W,hW⟩ := box (B.set_mem i); rw [← hW]; exact hm W }
  exact B'.ext (generateFrom_eq_prod axis_gen axis_gen axisSpan.isCountablySpanning axisSpan.isCountablySpanning).symm
    ((isPiSystem_Ico ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)).prod (isPiSystem_Ico ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)))
    fun s hs => by obtain ⟨W,rfl⟩ := box hs; exact he W

variable {Y : Type*} [MeasurableSpace Y]
/-- The micro-law integrated over a window, with **area** rather than
probability normalization. This is a restriction of one global spatial kernel. -/
def mixture (κ : Kernel Plane Y) (W : Window) : Measure Y := κ ∘ₘ volume.restrict W.region

instance (κ : Kernel Plane Y) [IsFiniteKernel κ] (W : Window) : IsFiniteMeasure (mixture κ W) := by
  unfold mixture; infer_instance

theorem integral_mixture (κ : Kernel Plane Y) [IsFiniteKernel κ] (W : Window) {f : Y → ℝ}
    (hf : Integrable f (mixture κ W)) : ∫ y, f y ∂mixture κ W = ∫ q in W.region, ∫ y, f y ∂κ q := by
  have hi := (Measure.integrable_compProd_snd_iff hf.aestronglyMeasurable).mpr hf
  rw [← Measure.integral_compProd hi]
  change ∫ y, f y ∂κ ∘ₘ volume.restrict W.region = _
  rw [← Measure.snd_compProd, Measure.snd]
  refine integral_map measurable_snd.aemeasurable ?_
  change AEStronglyMeasurable f ((volume.restrict W.region) ⊗ₘ κ).snd
  rw [Measure.snd_compProd]; exact hf.aestronglyMeasurable

theorem mixture_map {Z : Type*} [MeasurableSpace Z] (κ : Kernel Plane Y) {f : Y → Z} (hf : Measurable f) (W : Window) :
    mixture (κ.map f) W = (mixture κ W).map f := (Measure.map_comp _ _ hf).symm

theorem mixture_const (μ : Measure Y) (W : Window) : mixture (Kernel.const Plane μ) W = volume W.region • μ := by
  rw [mixture, Measure.const_comp, Measure.restrict_apply_univ]

/-- Equality of all rational window mixtures gives equality of the
conditional *measures*, off one spatial null set. -/
theorem ae_kernel_eq_of_mixtures [CountablyGenerated Y] {κ η : Kernel Plane Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ W : Window, mixture κ W = mixture η W) : κ =ᵐ[volume] η := by
  have hs (s : Set Y) (hs : MeasurableSet s) : (fun q => κ q s) =ᵐ[volume] fun q => η q s := by
    apply (withDensity_eq_iff_of_sigmaFinite (κ.measurable_coe hs).aemeasurable (η.measurable_coe hs).aemeasurable).mp
    apply ext_windows
    · intro W; rw [withDensity_apply _ (show MeasurableSet W.region from measurableSet_rect ..)]
      exact (lintegral_mono (μ := volume.restrict W.region) (g := fun _ => (1:ℝ≥0∞)) fun _ => prob_le_one).trans_lt (by simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ] using (show volume W.region < ∞ from finite_rect ..))
    · intro W; have he := congrArg (fun m : Measure Y => m s) (h W)
      simpa only [mixture, Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply hs η.aemeasurable,
        withDensity_apply _ (show MeasurableSet W.region from measurableSet_rect ..)] using he
  rw [← ae_toFinite (μ := (volume : Measure Plane))]
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod; intro s t hs' ht
  rw [Measure.compProd_apply_prod hs' ht, Measure.compProd_apply_prod hs' ht]
  exact lintegral_congr_ae (ae_restrict_of_ae ((toFinite_absolutelyContinuous (volume : Measure Plane)).ae_le (hs t ht)))

end
end E101.Stationary.Scenery

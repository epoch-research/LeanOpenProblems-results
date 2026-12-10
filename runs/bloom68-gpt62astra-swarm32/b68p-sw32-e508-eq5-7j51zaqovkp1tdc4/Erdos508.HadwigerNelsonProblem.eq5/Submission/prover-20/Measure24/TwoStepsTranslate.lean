import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Translation in L¹ for finite absolutely continuous planar laws

Adapted from TranslateAC32 (shared proof f-179). Multiplying by a strictly
positive Gaussian gives an ambient L¹ function. Its translates are continuous
in L¹ of volume. Along a subsubsequence we can divide out the weight a.e.,
transfer to the dominated measure, and apply dominated convergence there.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Measure24

/-- Translates of a bounded Borel function converge in `L¹(ν)` at every
translation parameter, for any finite planar measure `ν ≪ volume`. -/
theorem tendsto_translate_ac (ν : Measure ℂ) [IsFiniteMeasure ν] (hν : ν ≪ volume)
    {b : ℂ → ℝ} (hb : Measurable b) {M : ℝ} (hM : ∀ z, |b z| ≤ M) (x : ℂ) :
    Tendsto (fun y => ∫ z, |b (y + z) - b (x + z)| ∂ν) (𝓝 x) (𝓝 0) := by
  let w (z : ℂ) : ℝ := Real.exp (-‖z‖ ^ 2)
  have hw : Integrable w volume := by
    simpa [Complex.norm_exp, w, ← Complex.ofReal_pow] using!
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := 1) (by simp) 0 (0 : ℂ)).norm
  have hwc : Continuous w := by fun_prop
  have hw0 z : w z ≠ 0 := Real.exp_ne_zero _
  let f (z : ℂ) : ℝ := b z * w z
  have hf : MemLp f 1 volume := memLp_one_iff_integrable.mpr <|
    hw.bdd_mul hb.aestronglyMeasurable (ae_of_all volume hM)
  let addC : C(ℂ, C(ℂ, ℂ)) := (⟨_, continuous_add⟩ : C(ℂ × ℂ, ℂ)).curry
  have hadd y : MeasurePreserving (addC y) volume volume := measurePreserving_add_left volume y
  let g (y : ℂ) := Lp.compMeasurePreserving (addC y) (hadd y) (hf.toLp f)
  have geq y : (g y : ℂ → ℝ) =ᵐ[volume] fun z => f (y + z) :=
    (Lp.coeFn_compMeasurePreserving (hf.toLp f) (hadd y)).trans
      ((hadd y).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have hg : Tendsto g (𝓝 x) (𝓝 (g x)) :=
    Tendsto.compMeasurePreservingLp tendsto_const_nhds (addC.continuous.tendsto x) hadd (hadd x)
      (by simp)
  refine tendsto_of_subseq_tendsto fun ys hys => ?_
  obtain ⟨s, hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp (hg.comp hys)).exists_seq_tendsto_ae
  refine ⟨s, ?_⟩
  have hto : ∀ᵐ z ∂volume, Tendsto (fun n => b (ys (s n) + z)) atTop (𝓝 (b (x + z))) := by
    filter_upwards [hlim, geq x, ae_all_iff.mpr (fun n => geq (ys (s n)))] with z hz hx hy
    change Tendsto (fun n => (g (ys (s n))) z) atTop (𝓝 (g x z)) at hz
    simp only [hy, hx] at hz
    have h' : Tendsto (fun n => w (ys (s n) + z)) atTop (𝓝 (w (x + z))) :=
      (hwc.tendsto _).comp ((hys.comp hs.tendsto_atTop).add tendsto_const_nhds)
    simpa [f, hw0, Pi.div_def] using hz.div h' (hw0 _)
  have hto' := hν.ae_le hto
  have hm y : Measurable (fun z => b (y + z)) := hb.comp (measurable_const.add measurable_id)
  have h := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n z => |b (ys (s n) + z) - b (x + z)|) (f := fun _ => 0)
    (fun _ => 2 * M) (fun n => ((hm _).sub (hm _)).norm.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs, abs_abs]
      linarith [abs_sub (b (ys (s n) + z)) (b (x + z)), hM (ys (s n) + z), hM (x + z)])) (by
        filter_upwards [hto'] with z hz
        simpa using (hz.sub (tendsto_const_nhds (x := b (x + z)))).norm)
  simpa using h

end Measure24

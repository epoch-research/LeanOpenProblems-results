import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # The sum of two angular steps is nonsingular

A nonzero Jacobian gives a local lower bound on volumes of images. We apply this
on the regular part of the preimage of a null set, which is Lindelöf. For the
sum of two unit steps the only exceptional pairs have angle difference in `πℤ`.
-/

namespace Erdos508.Regular
namespace RimConstruction

open MeasureTheory Set Filter Topology
open scoped Real ENNReal NNReal

noncomputable section

/-- A plane map with a strict derivative and almost everywhere nonvanishing
Jacobian pulls back null sets to null sets. -/
private theorem preimage_null_of_det {f : ℝ × ℝ → ℝ × ℝ}
    {A : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)}
    (hf : ∀ p, HasStrictFDerivAt f (A p) p) (hdet : ∀ᵐ p, (A p).det ≠ 0)
    {s : Set (ℝ × ℝ)} (hs : volume s = 0) : volume (f ⁻¹' s) = 0 := by
  let good := {p | f p ∈ s ∧ (A p).det ≠ 0}
  have hgood : volume good = 0 := by
    apply compl_mem_ae_iff.1
    apply (HereditarilyLindelofSpace.isLindelof good).compl_mem_sets_of_nhdsWithin
    intro p hp
    let m := (|(A p).det|).toNNReal / 2
    have hd : 0 < (|(A p).det|).toNNReal := Real.toNNReal_pos.2 (abs_pos.2 hp.2)
    have hm : (m : ℝ≥0∞) < ENNReal.ofReal |(A p).det| :=
      ENNReal.coe_lt_coe.2 (NNReal.half_lt_self hd.ne')
    obtain ⟨δ, hδ, hpos⟩ := ((mul_le_addHaar_image_of_lt_det volume (A p) hm).and
      self_mem_nhdsWithin).exists
    obtain ⟨U, hU, happ⟩ := (hf p).approximates_deriv_on_nhds (Or.inr hpos)
    refine ⟨good ∩ U, inter_mem_nhdsWithin good hU, compl_mem_ae_iff.2 ?_⟩
    have him : volume (f '' (good ∩ U)) = 0 := measure_mono_null (by
      rintro _ ⟨q, hq, rfl⟩; exact hq.1.1) hs
    have hle := hδ (good ∩ U) f (happ.mono_set inter_subset_right)
    rw [him, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (by dsimp [m]; positivity)
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [hdet, measure_eq_zero_iff_ae_notMem.1 hgood] with p hp hg
  exact fun h => hg ⟨h, hp⟩

private def sumCoords (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos p.1 + Real.cos p.2, Real.sin p.1 + Real.sin p.2)

private def sumDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-Real.sin p.1, -Real.sin p.2; Real.cos p.1, Real.cos p.2]).toContinuousLinearMap

private theorem hasStrictFDerivAt_sumCoords (p : ℝ × ℝ) :
    HasStrictFDerivAt sumCoords (sumDeriv p) p := by
  rw [sumDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  exact (hasStrictFDerivAt_fst.cos.add hasStrictFDerivAt_snd.cos).prodMk
    (hasStrictFDerivAt_fst.sin.add hasStrictFDerivAt_snd.sin)

private theorem det_sumDeriv (p : ℝ × ℝ) : (sumDeriv p).det = -Real.sin (p.1 - p.2) := by
  simp only [sumDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of, Real.sin_sub]
  ring

private theorem ae_det_sumDeriv : ∀ᵐ p, (sumDeriv p).det ≠ 0 := by
  have hsin : ∀ᵐ x : ℝ, Real.sin x ≠ 0 := by
    filter_upwards [(countable_range (fun k : ℤ => (k : ℝ) * π)).ae_notMem volume] with x hx
    exact fun h => hx (Real.sin_eq_zero_iff.1 h)
  filter_upwards [(quasiMeasurePreserving_sub (volume : Measure ℝ) volume).ae hsin] with p hp
  simpa only [det_sumDeriv, neg_ne_zero] using hp

/-- The unrestricted two-angle sum map takes Lebesgue measure to a measure
absolutely continuous with respect to plane volume. -/
theorem angleSum_nonsingular : Measure.QuasiMeasurePreserving
    (fun p : ℝ × ℝ => Complex.exp (p.1 * Complex.I) + Complex.exp (p.2 * Complex.I))
    volume volume := by
  have hm : Measurable sumCoords := by unfold sumCoords; fun_prop
  have h : Measure.QuasiMeasurePreserving sumCoords volume volume := by
    refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_⟩
    rw [Measure.map_apply hm hs]
    exact preimage_null_of_det hasStrictFDerivAt_sumCoords ae_det_sumDeriv hzero
  have heq : (fun p : ℝ × ℝ => Complex.exp (p.1 * Complex.I) + Complex.exp (p.2 * Complex.I)) =
      Complex.measurableEquivRealProd.symm ∘ sumCoords := by
    funext p
    apply Complex.ext <;> simp [sumCoords, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [heq]
  exact (Complex.volume_preserving_equiv_real_prod.symm _).quasiMeasurePreserving.comp h

end

end RimConstruction
end Erdos508.Regular

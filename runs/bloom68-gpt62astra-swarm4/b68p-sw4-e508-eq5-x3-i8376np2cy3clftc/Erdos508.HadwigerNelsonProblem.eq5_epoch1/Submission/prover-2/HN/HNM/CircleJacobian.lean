import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Nonsingularity of the two-angle sum

For a strictly differentiable map, a nonvanishing determinant gives a local lower
bound on image volume. Thus a null set has null preimage on the regular locus.
For the sum of two unit vectors, the exceptional pairs lie on countably many lines.
-/

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Real NNReal ENNReal

namespace HNM.CircleConstruction
noncomputable section

/-- A strict derivative with a.e. nonzero determinant suffices for nonsingularity.
No global injectivity or measurability of the regular locus is needed. -/
private theorem nonsingular_of_ae_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E → E} {A : E → E →L[ℝ] E} (hf : ∀ x, HasStrictFDerivAt f (A x) x)
    (hdet : ∀ᵐ x ∂μ, (A x).det ≠ 0) : QuasiMeasurePreserving f μ μ := by
  have hfm : Measurable f := (continuous_iff_continuousAt.mpr
    fun x => (hf x).hasFDerivAt.continuousAt).measurable
  refine ⟨hfm, AbsolutelyContinuous.mk ?_⟩
  intro s hs hs0
  rw [Measure.map_apply hfm hs]
  let t := (f ⁻¹' s) ∩ {x | (A x).det ≠ 0}
  have heq : f ⁻¹' s =ᵐ[μ] t := by
    filter_upwards [hdet] with x hx
    exact propext ⟨fun h => ⟨h, hx⟩, And.left⟩
  rw [measure_congr heq]
  apply measure_null_of_locally_null t
  intro x hx
  have hd : 0 < Real.toNNReal |(A x).det| := Real.toNNReal_pos.mpr (abs_pos.mpr hx.2)
  let m : ℝ≥0 := Real.toNNReal |(A x).det| / 2
  have hm : (m : ℝ≥0∞) < ENNReal.ofReal |(A x).det| := ENNReal.coe_lt_coe.mpr (half_lt_self hd)
  obtain ⟨δ, hδ, hδpos⟩ := ((mul_le_addHaar_image_of_lt_det μ (A x) hm).and self_mem_nhdsWithin).exists
  obtain ⟨U, hU, happrox⟩ := (hf x).approximates_deriv_on_nhds (Or.inr hδpos)
  refine ⟨t ∩ U, inter_mem_nhdsWithin t hU, ?_⟩
  have hle := hδ (t ∩ U) f (happrox.mono_set inter_subset_right)
  have hi : f '' (t ∩ U) ⊆ s := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy.1.1
  rw [measure_mono_null hi hs0, nonpos_iff_eq_zero, mul_eq_zero] at hle
  exact hle.resolve_left (ENNReal.coe_ne_zero.mpr (half_pos hd).ne')

/-- Sum of the two steps, in Cartesian coordinates. -/
def pairSum (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos p.1 + Real.cos p.2, Real.sin p.1 + Real.sin p.2)

private def dPairSum (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-Real.sin p.1, -Real.sin p.2; Real.cos p.1, Real.cos p.2]).toContinuousLinearMap

private theorem deriv_pairSum (p : ℝ × ℝ) : HasStrictFDerivAt pairSum (dPairSum p) p := by
  rw [dPairSum, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  exact (hasStrictFDerivAt_fst.cos.add hasStrictFDerivAt_snd.cos).prodMk
    (hasStrictFDerivAt_fst.sin.add hasStrictFDerivAt_snd.sin)

private theorem det_pairSum (p : ℝ × ℝ) : (dPairSum p).det = Real.sin (p.2 - p.1) := by
  simp only [dPairSum, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of, Real.sin_sub]
  ring

theorem nonsingular_pairSum : QuasiMeasurePreserving pairSum volume volume := by
  apply nonsingular_of_ae_det volume deriv_pairSum
  simp_rw [det_pairSum]
  rw [Measure.volume_eq_prod]
  have hs : MeasurableSet {p : ℝ × ℝ | Real.sin (p.2 - p.1) ≠ 0} :=
    (isOpen_ne_fun (Real.continuous_sin.comp (continuous_snd.sub continuous_fst))
      continuous_const).measurableSet
  apply (ae_prod_iff_ae_ae hs).2
  apply ae_of_all
  intro x
  filter_upwards [(countable_range (fun k : ℤ => k * π + x)).ae_notMem volume] with y hy
  apply Real.sin_ne_zero_iff.mpr
  intro k hk
  apply hy
  exact ⟨k, by dsimp at hk ⊢; linarith⟩

end
end HNM.CircleConstruction

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Submission.R5Obstruction

/-!
# Null sets and sums of two points on the unit circle

`Circle` is the multiplicative unit circle in `ℂ`. Use any `MeasurableSpace Circle` with
`BorelSpace Circle`. For convenience `open scoped HNSumNull` supplies the Borel instances;
there is no new global instance on `Circle`.

In `ae_all_decompositions`, `good` is an arbitrary predicate on **ordered** pairs; all other
parameters (e.g. a fixed root and a plane) may occur in it. The input is product-a.e., and
the output is for **every** decomposition of a.e. planar point, not merely one branch.
`ae_pair_iff_ae_all_decompositions` gives the converse on `0 < ‖z‖ < 2`. The last section
supplies rooted plane coordinates and a common small translation for countably many incidences.
-/

noncomputable section
namespace HNSumNull

open Set Filter MeasureTheory Measure
open scoped ENNReal Real Topology

/-- The angular fundamental domain; `turn 0` is `(0, 2π]`. -/
def turn (a : ℝ) : Set ℝ := Ioc a (a + 2 * π)

/-- Uniform probability law on one full turn of real angles. -/
def angleLaw (a : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (turn a)

instance (a : ℝ) : IsProbabilityMeasure (angleLaw a) := by
  constructor
  simp only [angleLaw, Measure.smul_apply, Measure.restrict_apply_univ, turn, Real.volume_Ioc,
    add_sub_cancel_left, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

section CircleMeasure
variable [MeasurableSpace Circle] [BorelSpace Circle]

/-- The probability Haar measure on the multiplicative circle, transported from `Real.Angle`. -/
def circleHaar : Measure Circle :=
  (@AddCircle.haarAddCircle (2 * π) _).map AddCircle.homeomorphCircle'

instance : IsProbabilityMeasure circleHaar :=
  Measure.isProbabilityMeasure_map AddCircle.homeomorphCircle'.continuous.measurable.aemeasurable

instance : IsHaarMeasure circleHaar := by
  let e := AddCircle.homeomorphCircle'
  let ν := @AddCircle.haarAddCircle (2 * π) _
  have he := e.continuous.measurable
  have : IsMulLeftInvariant circleHaar := by
    constructor
    intro u
    obtain ⟨b, rfl⟩ := e.surjective u
    change ((ν.map e).map (e b * ·)) = ν.map e
    have heq : (e b * ·) ∘ e = e ∘ (b + ·) :=
      funext fun x ↦ (Real.Angle.toCircle_add b x).symm
    rw [Measure.map_map (by fun_prop) he, heq, ← Measure.map_map he (by fun_prop),
      map_add_left_eq_self]
  exact { toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }

/-- The **unnormalized** radian interval pushes forward to `2π` times Haar probability. -/
theorem measurePreserving_exp_radians (a : ℝ) :
    MeasurePreserving Circle.exp (volume.restrict (turn a))
      (ENNReal.ofReal (2 * π) • circleHaar) := by
  have h := (AddCircle.homeomorphCircle'.continuous.measurable.measurePreserving
    (volume : Measure (AddCircle (2 * π)))).comp (AddCircle.measurePreserving_mk (2 * π) a)
  change MeasurePreserving Circle.exp (volume.restrict (turn a))
    ((volume : Measure (AddCircle (2 * π))).map AddCircle.homeomorphCircle') at h
  rwa [AddCircle.volume_eq_smul_haarAddCircle, Measure.map_smul] at h

/-- The normalized full-turn angular law pushes forward to **any** Borel Haar probability. -/
theorem measurePreserving_exp (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (a : ℝ) : MeasurePreserving Circle.exp (angleLaw a) μ := by
  refine ⟨Circle.exp.continuous.measurable, ?_⟩
  rw [angleLaw, Measure.map_smul, (measurePreserving_exp_radians a).map_eq, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_smul]
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

end CircleMeasure

/-- The ordered circle two-sum. -/
def sumMap (p : Circle × Circle) : ℂ := (p.1 : ℂ) + (p.2 : ℂ)

/-- Every point of the closed disk is actually a sum, including the two singular radii. -/
theorem exists_sumMap_of_norm_le_two {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ∃ p : Circle × Circle, sumMap p = z := by
  let a := Real.arccos (‖z‖ / 2)
  have hcos : Real.cos a = ‖z‖ / 2 := Real.cos_arccos (by linarith [norm_nonneg z]) (by linarith)
  have hadd : (Circle.exp a : ℂ) + (Circle.exp (-a) : ℂ) = (‖z‖ : ℂ) := by
    apply Complex.ext
    · simp only [Circle.coe_exp, Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
        hcos, Complex.ofReal_re]; ring
    · simp only [Circle.coe_exp, Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
        add_neg_cancel, Complex.ofReal_im]
  refine ⟨(Circle.exp a * Circle.exp z.arg, Circle.exp (-a) * Circle.exp z.arg), ?_⟩
  simp only [sumMap, Circle.coe_mul, ← add_mul, hadd]
  exact Complex.norm_mul_exp_arg_mul_I z

@[fun_prop] theorem continuous_sumMap : Continuous sumMap :=
  (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

/-- The same map in real angular coordinates. -/
def angleSum (p : ℝ × ℝ) : ℂ := sumMap (Prod.map Circle.exp Circle.exp p)

private def coords (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos p.1 + Real.cos p.2, Real.sin p.1 + Real.sin p.2)

private lemma coords_angleSum (p : ℝ × ℝ) :
    Complex.measurableEquivRealProd (angleSum p) = coords p := by
  simp [angleSum, sumMap, coords, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- A null set of angle pairs has planar-null image. No measurability or injectivity hypothesis. -/
theorem volume_image_angleSum_eq_zero {s : Set (ℝ × ℝ)} (hs : volume s = 0) :
    volume (angleSum '' s) = 0 := by
  have hd : Differentiable ℝ coords := by unfold coords; fun_prop
  have hc := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hd.differentiableOn hs
  refine measure_mono_null ?_
    (Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_null hc)
  rintro z ⟨p, hp, rfl⟩
  exact ⟨p, hp, (coords_angleSum p).symm⟩

private theorem exp_covers_turn (a : ℝ) (u : Circle) : ∃ t ∈ turn a, Circle.exp t = u := by
  obtain ⟨r, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, ht, he⟩ := Circle.periodic_exp.exists_mem_Ioc Real.two_pi_pos r a
  exact ⟨t, ht, he.symm⟩

section Forward
variable [MeasurableSpace Circle] [BorelSpace Circle]

/-- The image of any product-Haar-null set of ordered pairs is planar null. -/
theorem volume_image_sumMap_eq_zero (μ : Measure Circle) [μ.IsHaarMeasure]
    {N : Set (Circle × Circle)} (hN : μ.prod μ N = 0) : volume (sumMap '' N) = 0 := by
  have hq := (measurePreserving_exp_radians 0).quasiMeasurePreserving.mono_right
    (smul_absolutelyContinuous.trans (absolutelyContinuous_isHaarMeasure circleHaar μ))
  have h := (QuasiMeasurePreserving.prodMap hq hq).preimage_null hN
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.restrict_apply'
    (show MeasurableSet (turn 0 ×ˢ turn 0) from measurableSet_Ioc.prod measurableSet_Ioc)] at h
  refine measure_mono_null ?_ (volume_image_angleSum_eq_zero h)
  rintro _ ⟨⟨u, v⟩, huv, rfl⟩
  obtain ⟨s, hs, rfl⟩ := exp_covers_turn 0 u
  obtain ⟨t, ht, rfl⟩ := exp_covers_turn 0 v
  exact ⟨(s, t), ⟨huv, hs, ht⟩, rfl⟩

/-- For almost every `z`, **every** ordered pair summing to `z` satisfies `good`. This
holds on the entire plane (vacuously outside the disk), hence on the regular annulus. -/
theorem ae_all_decompositions (μ : Measure Circle) [μ.IsHaarMeasure]
    {good : Circle → Circle → Prop} (h : ∀ᵐ p ∂μ.prod μ, good p.1 p.2) :
    ∀ᵐ z : ℂ, ∀ u v : Circle, (u : ℂ) + (v : ℂ) = z → good u v := by
  have hn := volume_image_sumMap_eq_zero μ (ae_iff.mp h)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with z hz u v huv
  by_contra hbad
  exact hz ⟨(u, v), hbad, huv⟩

/-- Restricted-measure form on `0 < ‖z‖ < 2`. -/
theorem ae_all_decompositions_regular (μ : Measure Circle) [μ.IsHaarMeasure]
    {good : Circle → Circle → Prop} (h : ∀ᵐ p ∂μ.prod μ, good p.1 p.2) :
    ∀ᵐ z ∂volume.restrict {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 2},
      ∀ u v : Circle, (u : ℂ) + (v : ℂ) = z → good u v :=
  (ae_all_decompositions μ h).filter_mono Measure.absolutelyContinuous_restrict.ae_le

/-- If the input uses iterated a.e., joint null measurability suffices to convert it to product
a.e. No such assumption is present in `ae_all_decompositions` itself. -/
theorem ae_all_decompositions_of_iterated (μ : Measure Circle) [μ.IsHaarMeasure]
    {good : Circle → Circle → Prop} (hm : NullMeasurableSet {p : Circle × Circle | good p.1 p.2} (μ.prod μ))
    (h : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, good u v) :
    ∀ᵐ z : ℂ, ∀ u v : Circle, (u : ℂ) + (v : ℂ) = z → good u v := by
  obtain ⟨B, hB, heq⟩ := hm
  have h' : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, (u, v) ∈ B := by
    filter_upwards [Measure.ae_ae_of_ae_prod heq, h] with u hB' hu
    filter_upwards [hB', hu] with v hv hv' using Eq.mp hv hv'
  apply ae_all_decompositions μ
  filter_upwards [heq, (Measure.ae_prod_mem_iff_ae_ae_mem hB).2 h'] with p hp hBp
  exact Eq.mpr hp hBp

end Forward

/-! ## The reverse direction

The determinant in angular coordinates is `sin (t-s)`. Each vertical section of its zero
set is countable. Off this critical set the strict derivative gives a local lower bound
on image volume (the argument of the more general `HNArcSumAC` angular calculation).
-/

private def jac (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-Real.sin p.1, -Real.sin p.2; Real.cos p.1, Real.cos p.2]).toContinuousLinearMap

private lemma deriv_coords (p : ℝ × ℝ) : HasStrictFDerivAt coords (jac p) p := by
  have hs := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := p)
  have ht := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := p)
  unfold coords jac
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  exact (hs.cos.add ht.cos).prodMk (hs.sin.add ht.sin)

private lemma ae_det_jac : ∀ᵐ p : ℝ × ℝ, (jac p).det ≠ 0 := by
  have hdet (p : ℝ × ℝ) : (jac p).det = Real.sin (p.2 - p.1) := by
    simp only [jac, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
      Matrix.det_fin_two_of, Real.sin_sub]
    ring
  simp only [hdet]
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae ?_).2
  · refine ae_of_all _ fun s ↦ ?_
    let g : ℤ → ℝ := fun n ↦ n * π + s
    filter_upwards [(countable_range g).ae_notMem volume] with t ht
    intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
    exact ht ⟨n, by dsimp [g]; linarith⟩
  · exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet

private lemma preimage_coords_null {N : Set (ℝ × ℝ)} (hN : volume N = 0) :
    volume (coords ⁻¹' N) = 0 := by
  let S := (coords ⁻¹' N) ∩ {p | (jac p).det ≠ 0}
  apply measure_mono_null_ae (t := S)
  · filter_upwards [ae_det_jac] with p hp using fun h ↦ ⟨h, hp⟩
  refine measure_null_of_locally_null S fun p hp ↦ ?_
  obtain ⟨m, hm, hm'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hp.2))
  obtain ⟨δ, hδ, hδpos⟩ :=
    ((mul_le_addHaar_image_of_lt_det volume (jac p) hm').and self_mem_nhdsWithin).exists
  obtain ⟨U, hU, hApprox⟩ := (deriv_coords p).approximates_deriv_on_nhds (Or.inr hδpos)
  refine ⟨U ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, ?_⟩
  have hzero : volume (coords '' (U ∩ S)) = 0 :=
    measure_mono_null (image_subset_iff.mpr fun q hq ↦ hq.2.1) hN
  have hle := hδ (U ∩ S) coords (hApprox.mono_set inter_subset_left)
  rw [hzero, nonpos_iff_eq_zero, mul_eq_zero] at hle
  exact hle.resolve_left hm.ne'

/-- Planar null sets pull back to null sets of angle pairs even on the unrestricted angle plane. -/
theorem quasiMeasurePreserving_angleSum : QuasiMeasurePreserving angleSum volume volume := by
  have hc : QuasiMeasurePreserving coords volume volume := by
    have hm : Measurable coords := by unfold coords; fun_prop
    refine ⟨hm, AbsolutelyContinuous.mk fun N hNm hN ↦ ?_⟩
    rw [Measure.map_apply hm hNm]
    exact preimage_coords_null hN
  have heq : angleSum = Complex.measurableEquivRealProd.symm ∘ coords := by
    funext p
    rw [Function.comp_apply, ← coords_angleSum, MeasurableEquiv.symm_apply_apply]
  rw [heq]
  exact Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp hc

section Reverse
variable [MeasurableSpace Circle] [BorelSpace Circle]

/-- The Haar-pair sum has law absolutely continuous with respect to planar volume.
Consequently `(.preimage_null hN)` needs no measurability of a planar null set `N`. -/
theorem quasiMeasurePreserving_sumMap (μ : Measure Circle) [μ.IsHaarMeasure] :
    QuasiMeasurePreserving sumMap (μ.prod μ) volume := by
  have ha : angleLaw 0 ≪ (volume : Measure ℝ) :=
    smul_absolutelyContinuous.trans absolutelyContinuous_restrict
  have hprod : (angleLaw 0).prod (angleLaw 0) ≪ (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact ha.prod ha
  have h := measurePreserving_exp circleHaar 0
  have habs := absolutelyContinuous_isHaarMeasure μ circleHaar
  refine QuasiMeasurePreserving.mono_left (μa := circleHaar.prod circleHaar) ?_ (habs.prod habs)
  refine ⟨continuous_sumMap.measurable, ?_⟩
  rw [← (h.prod h).map_eq, Measure.map_map continuous_sumMap.measurable (h.prod h).measurable]
  exact (quasiMeasurePreserving_angleSum.mono_left hprod).absolutelyContinuous

/-- Nullity of a pair set is equivalent to nullity of its planar image, even for arbitrary sets. -/
theorem prod_null_iff_image_sumMap_null (μ : Measure Circle) [μ.IsHaarMeasure]
    (N : Set (Circle × Circle)) : μ.prod μ N = 0 ↔ volume (sumMap '' N) = 0 :=
  ⟨volume_image_sumMap_eq_zero μ, fun hn ↦ measure_mono_null (subset_preimage_image _ _)
    ((quasiMeasurePreserving_sumMap μ).preimage_null hn)⟩

/-- The parallel endpoints `‖z‖ = 0, 2` carry no sum-law mass. -/
theorem ae_sumMap_regular (μ : Measure Circle) [μ.IsHaarMeasure] :
    ∀ᵐ p ∂μ.prod μ, 0 < ‖sumMap p‖ ∧ ‖sumMap p‖ < 2 := by
  have h := quasiMeasurePreserving_sumMap μ
  have h₂ := measure_eq_zero_iff_ae_notMem.mp (addHaar_sphere (volume : Measure ℂ) 0 2)
  filter_upwards [h.ae (volume.ae_ne 0), h.ae h₂] with p hp hq
  have hle : ‖sumMap p‖ ≤ 2 := by
    simpa only [sumMap, Circle.norm_coe, one_add_one_eq_two] using norm_add_le (p.1 : ℂ) (p.2 : ℂ)
  exact ⟨norm_pos_iff.mpr hp, hle.lt_of_ne (fun he ↦ hq (mem_sphere_zero_iff_norm.mpr he))⟩

/-- For the reverse bridge, knowing the planar property just on the open regular annulus suffices. -/
theorem quasiMeasurePreserving_sumMap_regular (μ : Measure Circle) [μ.IsHaarMeasure] :
    QuasiMeasurePreserving sumMap (μ.prod μ) (volume.restrict {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 2}) := by
  let A := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 2}
  have hr : (μ.prod μ).restrict (sumMap ⁻¹' A) = μ.prod μ :=
    restrict_eq_self_of_ae_mem (ae_sumMap_regular μ)
  rw [← hr]
  exact (quasiMeasurePreserving_sumMap μ).restrict (mapsTo_preimage sumMap A)

/-- Exact change of a.e. quantifiers; neither direction requires measurability of `good`. -/
theorem ae_pair_iff_ae_all_decompositions (μ : Measure Circle) [μ.IsHaarMeasure]
    {good : Circle → Circle → Prop} :
    (∀ᵐ p ∂μ.prod μ, good p.1 p.2) ↔
      ∀ᵐ z ∂volume.restrict {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 2},
        ∀ u v : Circle, (u : ℂ) + (v : ℂ) = z → good u v := by
  refine ⟨ae_all_decompositions_regular μ, fun h ↦ ?_⟩
  filter_upwards [(quasiMeasurePreserving_sumMap_regular μ).ae h] with p hp
  exact hp p.1 p.2 rfl

/-- Conversely, area restricted to the regular annulus is absolutely continuous with respect
to the sum law. Together with `quasiMeasurePreserving_sumMap_regular` this identifies the two
measure classes without a choice of inverse branch or an explicit density. -/
theorem regularVolume_absolutelyContinuous_map_sumMap (μ : Measure Circle) [μ.IsHaarMeasure] :
    volume.restrict {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 2} ≪ (μ.prod μ).map sumMap := by
  intro N hN
  have hpre := preimage_null_of_map_null continuous_sumMap.measurable.aemeasurable hN
  have hA : MeasurableSet {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 2} :=
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).measurableSet
  rw [Measure.restrict_apply' hA]
  refine measure_mono_null ?_ (volume_image_sumMap_eq_zero μ hpre)
  rintro z ⟨hzN, hz⟩
  obtain ⟨p, rfl⟩ := exists_sumMap_of_norm_le_two hz.2.le
  exact ⟨p, hzN, rfl⟩

end Reverse

section Applications
variable [MeasurableSpace Circle] [BorelSpace Circle]

/-- Use any volume-preserving coordinate chart, including a translated plane with its intrinsic
area. No claim about ambient higher-dimensional volume is needed. -/
theorem ae_all_decompositions_chart {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (L : ℂ ≃ᵐ E) (hL : MeasurePreserving L volume ν) (μ : Measure Circle) [μ.IsHaarMeasure]
    {good : Circle → Circle → Prop} (h : ∀ᵐ p ∂μ.prod μ, good p.1 p.2) :
    ∀ᵐ y ∂ν, ∀ u v : Circle, L ((u : ℂ) + (v : ℂ)) = y → good u v := by
  filter_upwards [hL.symm.quasiMeasurePreserving.ae (ae_all_decompositions μ h)] with y hy u v he
  exact hy u v (by rw [← he, MeasurableEquiv.symm_apply_apply])

/-- In particular the root `x` and the isometric model of the Euclidean plane are arbitrary. -/
theorem ae_all_decompositions_at_root {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) (L : ℂ ≃ₗᵢ[ℝ] E)
    (μ : Measure Circle) [μ.IsHaarMeasure] {good : Circle → Circle → Prop}
    (h : ∀ᵐ p ∂μ.prod μ, good p.1 p.2) :
    ∀ᵐ y : E, ∀ u v : Circle, x + L ((u : ℂ) + (v : ℂ)) = y → good u v := by
  let e := L.toMeasurableEquiv.trans (MeasurableEquiv.addLeft x)
  have he : MeasurePreserving e volume volume := (measurePreserving_add_left volume x).comp L.measurePreserving
  exact ae_all_decompositions_chart volume e he μ h

/-- For any orientation law, rotating a translated variable point is nonsingular in the *joint*
variables `(e,t)`. The fixed-`t` map is a translation followed by an isometric rotation. -/
theorem quasiMeasurePreserving_rotated_translate (μ : Measure Circle) [SFinite μ] (w : ℂ) :
    QuasiMeasurePreserving (fun p : ℂ × Circle ↦ (p.2 : ℂ) * (w + p.1)) (volume.prod μ) volume := by
  apply QuasiMeasurePreserving.prod_of_left
  · have hc : Continuous (fun p : ℂ × Circle ↦ (p.2 : ℂ) * (w + p.1)) :=
      (continuous_subtype_val.comp continuous_snd).mul (continuous_const.add continuous_fst)
    exact hc.measurable
  · exact ae_of_all _ fun t ↦
      ((rotation t).measurePreserving.comp (measurePreserving_add_left volume w)).quasiMeasurePreserving

/-- One common translation works for all the indices, for almost every common orientation.
The index family can be countable; a finite configuration is a special case. -/
theorem ae_translate_ae_rotate {ι : Type*} [Countable ι] (μ : Measure Circle) [SFinite μ]
    (w : ι → ℂ) {P : ι → ℂ → Prop} (h : ∀ i, ∀ᵐ z : ℂ, P i z) :
    ∀ᵐ e : ℂ, ∀ᵐ (t : Circle) ∂μ, ∀ i, P i ((t : ℂ) * (w i + e)) := by
  apply Measure.ae_ae_of_ae_prod (p := fun p : ℂ × Circle ↦ ∀ i, P i ((p.2 : ℂ) * (w i + p.1)))
  exact ae_all_iff.mpr fun i ↦ (quasiMeasurePreserving_rotated_translate μ (w i)).ae (h i)

/-- Pick the common translation in any prescribed positive-radius ball about zero. -/
theorem exists_small_translate_ae_rotate {ι : Type*} [Countable ι] (μ : Measure Circle) [SFinite μ]
    (w : ι → ℂ) {P : ι → ℂ → Prop} (h : ∀ i, ∀ᵐ z : ℂ, P i z) {r : ℝ} (hr : 0 < r) :
    ∃ e : ℂ, ‖e‖ < r ∧ ∀ᵐ (t : Circle) ∂μ, ∀ i, P i ((t : ℂ) * (w i + e)) := by
  have hp := (frequently_ae_mem_iff.mpr (Metric.measure_ball_pos volume (0 : ℂ) hr).ne').and_eventually
    (ae_translate_ae_rotate μ w h)
  obtain ⟨e, he, hg⟩ := hp.exists
  exact ⟨e, by simpa only [Metric.mem_ball, dist_zero_right] using he, hg⟩

/-- Direct application to a family of sections (e.g. one through each incidence of a finite
configuration). The sections may depend on the same translation `e` and need not be measurable.
`U` can impose any additional neighborhood condition on the chosen translation. -/
theorem exists_translate_ae_rotate_sections {ι : Type*} [Countable ι]
    (μ : Measure Circle) [μ.IsHaarMeasure] (w : ι → ℂ) (s : ι → ℂ → Circle)
    (hsec : ∀ᶠ e in 𝓝 (0 : ℂ), ∀ i, ‖w i + e - (s i e : ℂ)‖ = 1)
    {P : ι → ℂ → Circle → Prop} (h : ∀ i, ∀ᵐ p ∂μ.prod μ, P i (sumMap p) p.1)
    {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∃ e ∈ U, ∀ᵐ (t : Circle) ∂μ, ∀ i, P i ((t : ℂ) * (w i + e)) (t * s i e) := by
  have hg (i) : ∀ᵐ z : ℂ, ∀ u v : Circle, (u : ℂ) + (v : ℂ) = z → P i z u := by
    filter_upwards [ae_all_decompositions μ (good := fun u v ↦ P i ((u : ℂ) + (v : ℂ)) u) (h i)]
      with z hz u v huv
    simpa only [huv] using hz u v huv
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (inter_mem hU hsec)
  obtain ⟨e, he, ht⟩ := exists_small_translate_ae_rotate μ w hg hr
  obtain ⟨heU, heS⟩ := hsub (show e ∈ Metric.ball (0 : ℂ) r by simpa using he)
  refine ⟨e, heU, ?_⟩
  filter_upwards [ht] with t ht i
  let v : Circle := ⟨w i + e - (s i e : ℂ), mem_sphere_zero_iff_norm.mpr (heS i)⟩
  apply ht i (t * s i e) (t * v)
  change (t : ℂ) * (s i e : ℂ) + (t : ℂ) * (w i + e - (s i e : ℂ)) = _
  ring

end Applications

/-- Optional Borel instances for importers that have not already chosen them. -/
scoped instance : MeasurableSpace Circle := borel Circle
scoped instance : BorelSpace Circle := ⟨rfl⟩

end HNSumNull

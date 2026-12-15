import Submission.HN.RegularizePlanar
import Submission.HN.OrbitProjection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# The positive ordinary-translation projection of the lift

In real `L²`, scalar Lipschitz compositions preserve the continuous vectors.
The nearest-point characterization then gives positivity. Testing against
finite frame indicators shows that the projection is local on the ordinary
frame coordinate, including on the sigma-finite exhaustion bands.
-/

namespace HN.Regularize

open Set Filter Function MeasureTheory Topology
open scoped NNReal ENNReal InnerProductSpace

noncomputable section

namespace Factor

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- For nonnegative real functions, orthogonality means disjoint positive supports. -/
theorem ae_mul_eq_zero_of_inner_eq_zero {f g : Lp ℝ 2 μ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : ⟪f, g⟫_ℝ = 0) : ∀ᵐ z ∂μ, f z * g z = 0 := by
  have hn : 0 ≤ᵐ[μ] fun z => f z * g z := by
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf, (Lp.coeFn_nonneg g).mpr hg] with z hz hw
    exact mul_nonneg hz hw
  have he : (fun z => ⟪f z, g z⟫_ℝ) = fun z => f z * g z := by
    funext z
    rw [Real.inner_apply, mul_comm]
  have hi := L2.integrable_inner (𝕜 := ℝ) f g
  rw [he] at hi
  exact (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (by rwa [L2.inner_def, he] at h)

/-- Test the nearest-point orthogonality equation against the negative part of the
projected vector. Its integrand is nonnegative and strictly positive at any negative site. -/
theorem starProjection_nonneg_of_posPart (K : Submodule ℝ (Lp ℝ 2 μ))
    [K.HasOrthogonalProjection] (hK : ∀ f ∈ K, Lp.posPart f ∈ K)
    {f : Lp ℝ 2 μ} (hf : 0 ≤ f) : 0 ≤ K.starProjection f := by
  let w := K.starProjection f
  let u := Lp.negPart w
  have hu : u ∈ K := hK _ (K.neg_mem (K.starProjection_apply_mem f))
  have hi : ∫ z, ⟪(f - w) z, u z⟫_ℝ ∂μ = 0 := K.starProjection_inner_eq_zero f u hu
  have hn : 0 ≤ᵐ[μ] fun z => ⟪(f - w) z, u z⟫_ℝ := by
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf, Lp.coeFn_sub f w, Lp.coeFn_negPart_eq_max w]
      with z hz hw hu'
    change 0 ≤ ⟪(f - w) z, u z⟫_ℝ
    rw [hw, Pi.sub_apply, show u z = max (-w z) 0 from hu', Real.inner_apply]
    by_cases hz' : 0 ≤ w z
    · rw [max_eq_right (neg_nonpos.mpr hz'), mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr ((le_of_not_ge hz').trans hz)) (le_max_right _ _)
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (L2.integrable_inner (f - w) u)).mp hi
  apply (Lp.coeFn_nonneg w).mp
  filter_upwards [he, (Lp.coeFn_nonneg f).mpr hf, Lp.coeFn_sub f w, Lp.coeFn_negPart_eq_max w]
    with z hz hf' hw hu'
  change 0 ≤ w z
  by_contra! hz'
  change ⟪(f - w) z, u z⟫_ℝ = 0 at hz
  rw [hw, Pi.sub_apply, show u z = max (-w z) 0 from hu', Real.inner_apply,
    max_eq_left (neg_nonneg.mpr hz'.le)] at hz
  exact (mul_pos (sub_pos.mpr (hz'.trans_le hf')) (neg_pos.mpr hz')).ne' hz

/-- Multiplication of an `L²` vector by a measurable indicator. -/
def mask {s : Set S} (hs : MeasurableSet s) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ((Lp.memLp f).indicator hs).toLp (s.indicator f)

theorem mask_ae {s : Set S} (hs : MeasurableSet s) (f : Lp ℝ 2 μ) :
    (mask hs f : S → ℝ) =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp _

theorem mask_add_compl {s : Set S} (hs : MeasurableSet s) (f : Lp ℝ 2 μ) :
    mask hs f + mask hs.compl f = f := by
  apply Lp.ext
  filter_upwards [mask_ae hs f, mask_ae hs.compl f, Lp.coeFn_add (mask hs f) (mask hs.compl f)]
    with z hz hc ha
  rw [ha, Pi.add_apply, hz, hc]
  by_cases h : z ∈ s <;> simp [h]

end Factor

namespace InvariantLift

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable {ρ : AlgFrames →* (X ≃ₜ X)} {x₀ : X}
variable (L : InvariantLift ρ algebraicFrames.subtype x₀ frameHaar)

/-- The real `L²` representation used by the coefficient identity. -/
def frameRep : AlgFrames →* (Lp ℝ 2 L.measure ≃ₗᵢ[ℝ] Lp ℝ 2 L.measure) where
  toFun g := L.shiftLpEquiv (𝕜 := ℝ) g
  map_one' := LinearIsometryEquiv.ext (L.shiftLp_one (𝕜 := ℝ))
  map_mul' g h := LinearIsometryEquiv.ext (L.shiftLp_mul (𝕜 := ℝ) g h)

/-- The translation restriction of `frameRep`. -/
abbrev translationAction : HN.Orbit.Action AlgPlane (Lp ℝ 2 L.measure) :=
  HN.Orbit.Action.ofAlgFrames L.frameRep

/-- Orthogonal projection onto the ordinarily translation-continuous vectors. -/
abbrev factorProjection : Lp ℝ 2 L.measure →L[ℝ] Lp ℝ 2 L.measure :=
  L.translationAction.continuousProjection

theorem shift_compLp {g : ℝ → ℝ} {c : ℝ≥0} (hg : LipschitzWith c g) (h₀ : g 0 = 0)
    (h : AlgFrames) (f : Lp ℝ 2 L.measure) :
    L.shiftLp (𝕜 := ℝ) h (hg.compLp h₀ f) = hg.compLp h₀ (L.shiftLp (𝕜 := ℝ) h f) := by
  apply Lp.ext
  filter_upwards [L.shiftLp_ae (𝕜 := ℝ) h (hg.compLp h₀ f), L.shiftLp_ae (𝕜 := ℝ) h f,
    hg.coeFn_compLp h₀ (L.shiftLp (𝕜 := ℝ) h f),
    (L.measurePreserving_shift h).quasiMeasurePreserving.ae (hg.coeFn_compLp h₀ f)]
    with z hz hf hc ha
  simp only [hz, hc, hf, Function.comp_apply, ha]

/-- Any scalar Lipschitz function fixing zero preserves the real continuous factor. -/
theorem compLp_mem_translationSubmodule {g : ℝ → ℝ} {c : ℝ≥0} (hg : LipschitzWith c g)
    (h₀ : g 0 = 0) {f : Lp ℝ 2 L.measure} (hf : f ∈ L.translationAction.continuousSubmodule) :
    hg.compLp h₀ f ∈ L.translationAction.continuousSubmodule := by
  rw [L.translationAction.mem_continuousSubmodule_iff_continuous] at hf ⊢
  convert (hg.continuous_compLp h₀).comp hf using 1
  funext a
  exact L.shift_compLp hg h₀ (algTranslate a) f

theorem posPart_mem_translationSubmodule {f : Lp ℝ 2 L.measure}
    (hf : f ∈ L.translationAction.continuousSubmodule) :
    Lp.posPart f ∈ L.translationAction.continuousSubmodule :=
  L.compLp_mem_translationSubmodule Lp.lipschitzWith_pos_part (max_eq_right le_rfl) hf

theorem abs_mem_translationSubmodule {f : Lp ℝ 2 L.measure}
    (hf : f ∈ L.translationAction.continuousSubmodule) :
    |f| ∈ L.translationAction.continuousSubmodule := by
  have h : |f| = lipschitzWith_one_norm.compLp (norm_zero (E := ℝ)) f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_abs f, lipschitzWith_one_norm.coeFn_compLp (norm_zero (E := ℝ)) f]
      with z hz hn
    rw [hz, hn, Function.comp_apply, Real.norm_eq_abs]
  rw [h]
  exact L.compLp_mem_translationSubmodule lipschitzWith_one_norm norm_zero hf

theorem factorProjection_nonneg {f : Lp ℝ 2 L.measure} (hf : 0 ≤ f) :
    0 ≤ L.factorProjection f :=
  Factor.starProjection_nonneg_of_posPart _ (fun _ h => L.posPart_mem_translationSubmodule h) hf

theorem factorProjection_mono : Monotone L.factorProjection := by
  intro f g h
  exact sub_nonneg.mp (by rw [← map_sub]; exact L.factorProjection_nonneg (sub_nonneg.mpr h))

/-- Every square-integrable ordinary frame function is already in the factor. -/
theorem pullFrame_mem_translationSubmodule (f : Lp ℝ 2 frameHaar) :
    L.pullFrame (𝕜 := ℝ) f ∈ L.translationAction.continuousSubmodule := by
  rw [L.translationAction.mem_continuousSubmodule_iff_continuous]
  convert (L.continuous_ordinaryFrameOrbit (𝕜 := ℝ) (by simp) f).comp
    (continuous_subtype_val.comp continuous_algTranslate) using 1
  funext a
  exact (L.ordinaryFrameOrbit_eq_shift (𝕜 := ℝ) f (algTranslate a)).symm

theorem factorProjection_pullFrame (f : Lp ℝ 2 frameHaar) :
    L.factorProjection (L.pullFrame (𝕜 := ℝ) f) = L.pullFrame (𝕜 := ℝ) f :=
  (L.translationAction.continuousSubmodule : Submodule ℝ (Lp ℝ 2 L.measure)).starProjection_eq_self_iff.mpr
    (L.pullFrame_mem_translationSubmodule f)

/-- The indicator of any finite-measure ordinary frame set, on the lift. -/
def frameIndicator {s : Set Frames} (hs : MeasurableSet s) (hm : frameHaar s ≠ ∞) :
    Lp ℝ 2 L.measure :=
  L.pullFrame (𝕜 := ℝ) (indicatorConstLp 2 hs hm 1)

omit [BorelSpace X] in
theorem frameIndicator_ae {s : Set Frames} (hs : MeasurableSet s) (hm : frameHaar s ≠ ∞) :
    (L.frameIndicator hs hm : X × Frames → ℝ) =ᵐ[L.measure]
      (Prod.snd ⁻¹' s).indicator (fun _ => 1) := by
  have h := Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hs hm (1 : ℝ)) L.measurePreserving_snd
  refine h.trans ((L.measurePreserving_snd.quasiMeasurePreserving.ae
    (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hm) (c := (1 : ℝ)))).mono fun z hz => ?_)
  exact hz.trans (rfl : s.indicator (fun _ => (1 : ℝ)) z.2 = _)

/-- A nonnegative vector supported on a set of frames stays supported there.
Use fixed finite indicators to test its projection on the complements of the set. -/
private theorem factorProjection_vanish_outside_of_nonneg {s : Set Frames} (hs : MeasurableSet s)
    {f : Lp ℝ 2 L.measure} (hn : 0 ≤ f) (hf : ∀ᵐ z ∂L.measure, z.2 ∉ s → f z = 0) :
    ∀ᵐ z ∂L.measure, z.2 ∉ s → L.factorProjection f z = 0 := by
  let t (n : ℕ) := frameBand n \ s
  have h (n : ℕ) : ∀ᵐ z ∂L.measure, z.2 ∈ t n → L.factorProjection f z = 0 := by
    have ht : MeasurableSet (t n) := (isCompact_frameBand _).measurableSet.diff hs
    have hfin : frameHaar (t n) ≠ ∞ :=
      ((measure_mono sdiff_subset).trans_lt (isCompact_frameBand _).measure_lt_top).ne
    let b := L.frameIndicator ht hfin
    have hb := L.frameIndicator_ae ht hfin
    have hb₀ : 0 ≤ b := (Lp.coeFn_nonneg _).mp (hb.mono fun z hz => by
      change 0 ≤ b z
      rw [hz]
      exact indicator_nonneg (fun _ _ => zero_le_one) _)
    have he : ⟪f, b⟫_ℝ = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hb, hf] with z hz hzf
      by_cases hz' : z.2 ∈ t n
      · change ⟪f z, b z⟫_ℝ = 0
        rw [hzf hz'.2, Real.inner_apply, zero_mul]
      · change ⟪f z, b z⟫_ℝ = 0
        dsimp only [b]
        rw [hz, indicator_of_notMem (show z ∉ Prod.snd ⁻¹' t n from hz') _, Real.inner_apply, mul_zero]
    have he' : ⟪L.factorProjection f, b⟫_ℝ = 0 := by
      have hfix : L.factorProjection b = b := L.factorProjection_pullFrame _
      rw [(L.translationAction.continuousSubmodule : Submodule ℝ (Lp ℝ 2 L.measure)).inner_starProjection_left_eq_right,
        hfix, he]
    filter_upwards [Factor.ae_mul_eq_zero_of_inner_eq_zero (L.factorProjection_nonneg hn) hb₀ he', hb]
      with z hz hzb hzt
    rwa [hzb, indicator_of_mem (show z ∈ Prod.snd ⁻¹' t n from hzt) _, mul_one] at hz
  filter_upwards [eventually_countable_forall.mpr h] with z hz hzs
  obtain ⟨n, hn⟩ := exists_nat_ge ‖frameApply z.2 0‖
  exact hz n ⟨hn, hzs⟩

/-- Ordinary frame support is preserved by the projection, also for signed vectors. -/
theorem factorProjection_vanish_outside {s : Set Frames} (hs : MeasurableSet s)
    {f : Lp ℝ 2 L.measure} (hf : ∀ᵐ z ∂L.measure, z.2 ∉ s → f z = 0) :
    ∀ᵐ z ∂L.measure, z.2 ∉ s → L.factorProjection f z = 0 := by
  have ha : ∀ᵐ z ∂L.measure, z.2 ∉ s → |f| z = 0 := by
    filter_upwards [hf, Lp.coeFn_abs f] with z hz habs hzs
    rw [habs, hz hzs, abs_zero]
  have h := L.factorProjection_vanish_outside_of_nonneg hs (abs_nonneg f) ha
  have h₁ := (Lp.coeFn_le _ _).mpr (L.factorProjection_mono (le_abs_self f))
  have hnegabs : -|f| ≤ f := (Lp.coeFn_le _ _).mp (by
    filter_upwards [Lp.coeFn_neg |f|, Lp.coeFn_abs f] with z hz ha
    rw [hz, Pi.neg_apply, ha]
    exact neg_abs_le _)
  have h₂ := (Lp.coeFn_le _ _).mpr (L.factorProjection_mono hnegabs)
  rw [map_neg] at h₂
  filter_upwards [h, h₁, h₂, Lp.coeFn_neg (L.factorProjection |f|)] with z hz hle hge hneg hzs
  rw [hz hzs] at hle
  rw [hneg, Pi.neg_apply, hz hzs, neg_zero] at hge
  exact le_antisymm hle hge

/-- Projection commutes with multiplication by any ordinary frame indicator. -/
theorem factorProjection_mask {s : Set Frames} (hs : MeasurableSet s) (f : Lp ℝ 2 L.measure) :
    L.factorProjection (Factor.mask (hs.preimage measurable_snd) f) =
      Factor.mask (hs.preimage measurable_snd) (L.factorProjection f) := by
  let u := Factor.mask (hs.preimage measurable_snd) f
  let v := Factor.mask (hs.compl.preimage measurable_snd) f
  have hu := L.factorProjection_vanish_outside hs (f := u) (by
    filter_upwards [Factor.mask_ae (hs.preimage measurable_snd) f] with z hz hzs
    exact hz.trans (indicator_of_notMem (show z ∉ Prod.snd ⁻¹' _ from hzs) _))
  have hv := L.factorProjection_vanish_outside hs.compl (f := v) (by
    filter_upwards [Factor.mask_ae (hs.compl.preimage measurable_snd) f] with z hz hzs
    exact hz.trans (indicator_of_notMem (show z ∉ Prod.snd ⁻¹' (sᶜ : Set Frames) from hzs) _))
  have hadd : L.factorProjection u + L.factorProjection v = L.factorProjection f := by
    rw [← map_add, Factor.mask_add_compl (hs.preimage measurable_snd)]
  apply Lp.ext
  filter_upwards [hu, hv, Factor.mask_ae (hs.preimage measurable_snd) (L.factorProjection f),
    Lp.coeFn_add (L.factorProjection u) (L.factorProjection v)] with z hz hw hm ha
  rw [hadd, Pi.add_apply] at ha
  by_cases hzs : z.2 ∈ s
  · rw [hw (by simpa using hzs), add_zero] at ha
    rw [hm, indicator_of_mem (show z ∈ Prod.snd ⁻¹' s from hzs)]
    exact ha.symm
  · rw [hm, indicator_of_notMem (show z ∉ Prod.snd ⁻¹' s from hzs)]
    exact hz hzs

end InvariantLift

end

end HN.Regularize

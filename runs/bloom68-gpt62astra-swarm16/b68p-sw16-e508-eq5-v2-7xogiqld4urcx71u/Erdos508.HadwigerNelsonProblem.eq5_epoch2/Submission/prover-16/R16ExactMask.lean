import Mathlib
import Submission.HNDraft.Contact

/-! # From approximate binary circle masks to exact binary sign and planar a.e. exclusions

Standalone Mathlib-only module. No radial completion or compactness axiom.
See `R16Mask.exists_binary_of_masks` and `R16Mask.BinaryRim.conull_threeColor`. -/

/-! Fixed-test weak limits, and passage of orbit and coverage inequalities to the limit. -/
noncomputable section
namespace R16Mask
open MeasureTheory Measure Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Definitionally the tests of `HNProfile.Tests` (f-91); no compactness needed here. -/
def Tests (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) :=
  ∀ w : X → ℝ, Integrable w μ → Tendsto (fun n ↦ ∫ t, f n t * w t ∂μ) atTop
    (𝓝 (∫ t, g t * w t ∂μ))

/-- These two fields are those of `HNProfile.UnitMass`. -/
structure Weight (μ : Measure X) (g : X → ℝ) : Prop where
  meas : AEStronglyMeasurable g μ
  range : ∀ᵐ t ∂μ, 0 ≤ g t ∧ g t ≤ 1

lemma Weight.bound {g : X → ℝ} (hg : Weight μ g) : ∀ᵐ t ∂μ, ‖g t‖ ≤ 1 :=
  hg.range.mono fun _ h ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

lemma Weight.integrable [IsFiniteMeasure μ] {g : X → ℝ} (hg : Weight μ g) : Integrable g μ :=
  .of_bound hg.meas 1 hg.bound

lemma Weight.pair {f w : X → ℝ} (hf : Weight μ f) (hw : Integrable w μ) :
    Integrable (fun t ↦ f t * w t) μ := hw.bdd_mul hf.meas hf.bound

lemma Weight.comp_mp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {u : Y → X} {g : X → ℝ}
    (h : MeasurePreserving u ν μ) (hg : Weight μ g) : Weight ν (g ∘ u) :=
  ⟨hg.meas.comp_measurePreserving h, h.quasiMeasurePreserving.tendsto_ae hg.range⟩

lemma Tests.onSet {f : ℕ → X → ℝ} {g : X → ℝ} (ht : Tests μ f g) {s : Set X}
    (hs : MeasurableSet s) (hs' : μ s ≠ ∞) :
    Tendsto (fun n ↦ ∫ t in s, f n t ∂μ) atTop (𝓝 (∫ t in s, g t ∂μ)) := by
  specialize ht (s.indicator (fun _ ↦ 1)) ((integrableOn_const hs').integrable_indicator hs)
  simpa only [← Set.indicator_mul_right, mul_one, integral_indicator hs] using ht

lemma Tests.add {f f' : ℕ → X → ℝ} {g g' : X → ℝ} (h : Tests μ f g) (h' : Tests μ f' g')
    (hf : ∀ n, Weight μ (f n)) (hf' : ∀ n, Weight μ (f' n)) (hg : Weight μ g)
    (hg' : Weight μ g') : Tests μ (fun n t ↦ f n t + f' n t) (fun t ↦ g t + g' t) := by
  intro w hw
  simpa only [add_mul, integral_add ((hf _).pair hw) ((hf' _).pair hw),
    integral_add (hg.pair hw) (hg'.pair hw)] using (h w hw).add (h' w hw)

lemma Tests.ae_le_one [IsFiniteMeasure μ] {f : ℕ → X → ℝ} {g : X → ℝ} (ht : Tests μ f g)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ) (hle : ∀ n, ∀ᵐ t ∂μ, f n t ≤ 1) :
    ∀ᵐ t ∂μ, g t ≤ 1 :=
  ae_le_of_forall_setIntegral_le hg (integrable_const (1:ℝ)) fun _s hs hm ↦
    le_of_tendsto (ht.onSet hs hm.ne) (.of_forall fun n ↦ integral_mono_ae
      (hf n).integrableOn (integrable_const 1) (ae_restrict_of_ae (hle n)))

/-- Total coverage only has to converge in mass; no pointwise convergence. -/
theorem ae_cover_of_tests [IsFiniteMeasure μ] {f : Bool → ℕ → X → ℝ} {g : Bool → X → ℝ}
    (hf : ∀ i n, Weight μ (f i n)) (hg : ∀ i, Weight μ (g i)) (ht : ∀ i, Tests μ (f i) (g i))
    (hle : ∀ n, ∀ᵐ t ∂μ, f false n t + f true n t ≤ 1)
    (hcov : Tendsto (fun n ↦ ∫ t, f false n t + f true n t ∂μ) atTop (𝓝 (μ.real univ))) :
    ∀ᵐ t ∂μ, g false t + g true t = 1 := by
  have H := (ht false).add (ht true) (hf false) (hf true) (hg false) (hg true)
  have Hle := H.ae_le_one (fun n ↦ (hf false n).integrable.add (hf true n).integrable)
    ((hg false).integrable.add (hg true).integrable) hle
  apply (integral_eq_iff_of_ae_le ((hg false).integrable.add (hg true).integrable)
    (integrable_const (1:ℝ)) Hle).mp
  have h := H (fun _ ↦ (1:ℝ)) (integrable_const 1)
  simp only [mul_one] at h
  simpa using tendsto_nhds_unique h hcov

variable [mCircle : MeasurableSpace Circle] [BorelSpace Circle]
variable {ν : Measure Circle} [ν.IsMulLeftInvariant]

lemma Tests.rot {f : ℕ → Circle → ℝ} {g : Circle → ℝ} (ht : Tests ν f g) (r : Circle) :
    Tests ν (fun n t ↦ f n (r*t)) (fun t ↦ g (r*t)) := by
  intro w hw
  have update (a : Circle → ℝ) : (∫ t, a t * w (r⁻¹ * t) ∂ν) = ∫ t, a (r*t) * w t ∂ν := by
    simpa using (integral_mul_left_eq_self (μ := ν) (fun t ↦ a t * w (r⁻¹*t)) r).symm
  simpa only [← update] using ht (fun t ↦ w (r⁻¹*t))
    ((measurePreserving_mul_left ν r⁻¹).integrable_comp_of_integrable hw)

/-- The same-color bound at rotated directions is linear, so it passes to two *dependent*
coordinates without asserting convergence of any product along that rotation. -/
theorem ae_rot_le_one [IsFiniteMeasure ν] {f : ℕ → Circle → ℝ} {g : Circle → ℝ}
    (hf : ∀ n, Weight ν (f n)) (hg : Weight ν g) (ht : Tests ν f g) (r : Circle)
    (hrot : ∀ n, ∀ᵐ t ∂ν, f n t + f n (r*t) ≤ 1) : ∀ᵐ t ∂ν, g t + g (r*t) ≤ 1 := by
  have hfr (n) := (hf n).comp_mp (h := measurePreserving_mul_left ν r)
  have hgr := hg.comp_mp (h := measurePreserving_mul_left ν r)
  exact (ht.add (ht.rot r) hf hfr hg hgr).ae_le_one
    (fun n ↦ (hf n).integrable.add (hfr n).integrable) (hg.integrable.add hgr.integrable) hrot

end R16Mask
end

/-! Strong L¹ stability of a fixed planar color indicator sampled by translating an
absolutely continuous displacement law. Neither the indicator nor the law has to have
pointwise continuous data. -/
noncomputable section
namespace R16Mask
open MeasureTheory Measure Filter Set
open scoped Topology ENNReal

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {d : Y → ℂ}

def bit {X : Type*} (s : Set X) : X → ℝ := s.indicator (fun _ ↦ 1)

lemma bit_bounds {X : Type*} (s : Set X) (t : X) : 0 ≤ bit s t ∧ bit s t ≤ 1 := by
  by_cases h : t ∈ s <;> simp [bit, h]

private lemma bit_meas {X : Type*} [MeasurableSpace X] {ν : Measure X} {s : Set X}
    (hs : NullMeasurableSet s ν) : AEMeasurable (bit s) ν := aemeasurable_const.indicator₀ hs

/-- Transfer of a.e. measurability at *every* center, never sampling a singular rim slice. -/
lemma addDisp_qmp (hd : QuasiMeasurePreserving d ν volume) (x : ℂ) :
    QuasiMeasurePreserving (fun p ↦ x + d p) ν volume :=
  (measurePreserving_add_left volume x).quasiMeasurePreserving.comp hd

/-- RN/`L¹` proof of translation integral continuity, as in HNTranslationIntegral (f-98). -/
private lemma continuous_int_bit {η : Measure ℂ} [IsFiniteMeasure η] (hη : η ≪ volume)
    {s : Set ℂ} (hs : NullMeasurableSet s volume) : Continuous (fun x : ℂ ↦ ∫ z, bit s (x+z) ∂η) := by
  let ρ : ℂ → ℝ := fun y ↦ (η.rnDeriv volume y).toReal
  have hρ : MemLp ρ 1 volume := memLp_one_iff_integrable.mpr Measure.integrable_toReal_rnDeriv
  have hχ : MemLp (bit s) ∞ volume := memLp_top_of_bound (bit_meas hs).aestronglyMeasurable 1
    (.of_forall fun z ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (bit_bounds s z).1] using (bit_bounds s z).2)
  let T (x : ℂ) := DomAddAct.mk (-x) +ᵥ hρ.toLp ρ
  let : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hT : Continuous T := (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
  have hrep (x : ℂ) : ⇑(T x) =ᵐ[volume] fun z ↦ ρ (-x + z) := by
    dsimp only [T]; rw [DomAddAct.mk_vadd_toLp]; exact MemLp.coeFn_toLp _
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure ℂ) ∞ 1 (hχ.toLp (bit s))
  refine (P.continuous.comp hT).congr fun x ↦ ?_
  change P (T x) = _
  dsimp only [P]; rw [ContinuousLinearMap.lpPairing_eq_integral]
  calc
    ∫ z, hχ.toLp (bit s) z * T x z = ∫ z, ρ (-x + z) * bit s z := by
      apply integral_congr_ae
      filter_upwards [hχ.coeFn_toLp, hrep x] with z hz ht
      rw [hz, ht, mul_comm]
    _ = ∫ y, ρ y * bit s (x + y) := by
      simpa only [neg_add_cancel_left] using
        (integral_add_left_eq_self (μ := volume) (fun z ↦ ρ (-x + z) * bit s z) x).symm
    _ = ∫ y, bit s (x + y) ∂η := integral_toReal_rnDeriv_mul hη

private lemma int_bit_comp [IsFiniteMeasure ν] (hd : QuasiMeasurePreserving d ν volume)
    {s : Set ℂ} (hs : NullMeasurableSet s volume) : Continuous (fun x : ℂ ↦ ∫ p, bit s (x+d p) ∂ν) := by
  refine (continuous_int_bit hd.absolutelyContinuous hs).congr fun x ↦ integral_map hd.measurable.aemeasurable ?_
  exact ((bit_meas hs).comp_quasiMeasurePreserving
    ((measurePreserving_add_left volume x).quasiMeasurePreserving.mono_left hd.absolutelyContinuous)).aestronglyMeasurable

/-- Strong L¹ convergence of *translated samples*, not just convergence of their integrals.
Split at the limiting event and apply translation-integral continuity on both restrictions. -/
theorem tendsto_translated_bit [IsFiniteMeasure ν] (hd : QuasiMeasurePreserving d ν volume)
    {s : Set ℂ} (hs : NullMeasurableSet s volume) {x : ℂ} {xn : ℕ → ℂ} (hx : Tendsto xn atTop (𝓝 x)) :
    Tendsto (fun n ↦ ∫ p, |bit s (xn n+d p) - bit s (x+d p)| ∂ν) atTop (𝓝 0) := by
  let D := (fun p ↦ x+d p) ⁻¹' s
  have hD : NullMeasurableSet D ν := hs.preimage (addDisp_qmp hd x)
  have hcont := (int_bit_comp (hd.mono_left (absolutelyContinuous_restrict (s := D))) hs.compl).add
    (int_bit_comp (hd.mono_left (absolutelyContinuous_restrict (s := Dᶜ))) hs)
  have eqn (z : ℂ) : (∫ p in D, bit sᶜ (z+d p) ∂ν) + (∫ p in Dᶜ, bit s (z+d p) ∂ν) =
      ∫ p, |bit s (z+d p) - bit s (x+d p)| ∂ν := by
    have hInt (w : ℂ) : Integrable (fun p ↦ bit s (w+d p)) ν := by
      apply Integrable.of_bound ((bit_meas hs).comp_quasiMeasurePreserving (addDisp_qmp hd w)).aestronglyMeasurable 1
      exact .of_forall fun p ↦ by
        change |bit s (w+d p)| ≤ 1
        rw [abs_of_nonneg (bit_bounds s _).1]; exact (bit_bounds s _).2
    have habs : Integrable (fun p ↦ |bit s (z+d p) - bit s (x+d p)|) ν := ((hInt z).sub (hInt x)).norm
    rw [← integral_add_compl₀ hD habs]
    congr 1
    · apply setIntegral_congr_fun₀ hD
      intro p hp; change x+d p ∈ s at hp
      by_cases h : z+d p ∈ s <;> simp [bit,h,hp]
    · apply setIntegral_congr_fun₀ hD.compl
      intro p hp; change x+d p ∉ s at hp
      by_cases h : z+d p ∈ s <;> simp [bit,h,hp]
  have hlim := ((hcont.congr eqn).tendsto x).comp hx
  simpa [Function.comp_def] using hlim

end R16Mask
end

/-! Haar probability on the multiplicative circle from angular parameters. -/
noncomputable section
namespace R16Mask
open MeasureTheory Measure Set Filter Function
open scoped ENNReal Topology
variable [mCircle : MeasurableSpace Circle] [BorelSpace Circle]
local instance : MeasurableSpace (Additive Circle) := mCircle
local instance : BorelSpace (Additive Circle) := ⟨BorelSpace.measurable_eq (α := Circle)⟩
variable (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

private def phaseHom : AddCircle (2*Real.pi) →+ Additive Circle where
  toFun := Real.Angle.toCircle
  map_zero' := Real.Angle.toCircle_zero
  map_add' := Real.Angle.toCircle_add

private lemma phase_mp : MeasurePreserving (fun t : AddCircle (2*Real.pi) ↦ Real.Angle.toCircle t) AddCircle.haarAddCircle μ := by
  let ν : Measure (Additive Circle) := μ
  let : ν.IsAddLeftInvariant := ⟨IsMulLeftInvariant.map_mul_left_eq_self (μ := μ)⟩
  let : ν.IsAddHaarMeasure := { toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts μ),
                                  toIsOpenPosMeasure := inferInstanceAs μ.IsOpenPosMeasure }
  apply AddMonoidHom.measurePreserving (f := phaseHom) (ν := ν)
  · exact AddCircle.homeomorphCircle'.continuous
  · exact AddCircle.homeomorphCircle'.surjective
  · change AddCircle.haarAddCircle univ = μ univ; simp

/-- The exponential on one radian turn sends arclength to `2π` times Haar probability. -/
theorem exp_mp : MeasurePreserving Circle.exp
    (volume.restrict (Ioc (-Real.pi) Real.pi)) (ENNReal.ofReal (2*Real.pi) • μ) := by
  have ha := AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)
  have hb := (phase_mp μ).smul_measure (ENNReal.ofReal (2*Real.pi))
  rw [← AddCircle.volume_eq_smul_haarAddCircle] at hb
  convert hb.comp ha using 1 <;> try rfl
  congr 2; ring

/-- Unit sum map on the multiplicative circle. -/
def rimSum (p : Circle × Circle) : ℂ := (p.1:ℂ) + (p.2:ℂ)

lemma measurable_rimSum : Measurable rimSum := by unfold rimSum; fun_prop

private def xy (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos p.1 + Real.cos p.2, Real.sin p.1 + Real.sin p.2)

private def deriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-Real.sin p.1, -Real.sin p.2; Real.cos p.1, Real.cos p.2]).toContinuousLinearMap

omit mCircle [BorelSpace Circle] in
private lemma xy_deriv (p : ℝ × ℝ) : HasStrictFDerivAt xy (deriv p) p := by
  unfold xy deriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  exact ((hasStrictFDerivAt_fst.cos).add (hasStrictFDerivAt_snd.cos)).prodMk
    (hasStrictFDerivAt_fst.sin.add hasStrictFDerivAt_snd.sin)

omit mCircle [BorelSpace Circle] in
private lemma det_deriv (p : ℝ × ℝ) : (deriv p).det = Real.sin (p.2-p.1) := by
  simp only [deriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of,
    Real.sin_sub]; ring

omit mCircle [BorelSpace Circle] in
private lemma coords_sum (p : ℝ × ℝ) :
    Complex.measurableEquivRealProd (rimSum (Prod.map Circle.exp Circle.exp p)) = xy p := by
  simp [rimSum, xy, Complex.measurableEquivRealProd_apply]

omit mCircle [BorelSpace Circle] in
/-- Unit-vector specialization of the angle-sum AC argument of HNArcSumAC (f-82).
Only parallel and antiparallel angles are critical. -/
private lemma raw_sum_ac : QuasiMeasurePreserving (rimSum ∘ Prod.map Circle.exp Circle.exp) volume volume := by
  have reg : ∀ᵐ p : ℝ × ℝ, (deriv p).det ≠ 0 := by
    simp only [det_deriv, Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet).2
    refine ae_of_all _ fun s ↦ ?_
    filter_upwards [(countable_range (fun n : ℤ ↦ n*Real.pi+s)).ae_notMem volume] with t ht
    rintro he; obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp he
    exact ht ⟨n, by linarith⟩
  have mxy : Measurable xy := by unfold xy; fun_prop
  have hxy : QuasiMeasurePreserving xy volume volume := by
    refine ⟨mxy, AbsolutelyContinuous.mk fun U hU h0 ↦ ?_⟩
    rw [Measure.map_apply mxy hU]
    let S := (xy ⁻¹' U) ∩ {p | (deriv p).det ≠ 0}
    apply measure_mono_null_ae (t := S) (reg.mono fun p hr h ↦ ⟨h,hr⟩)
    refine measure_null_of_locally_null S fun p hp ↦ ?_
    obtain ⟨m, hm, hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr hp.2))
    obtain ⟨δ, hδ, hpos⟩ :=
      ((mul_le_addHaar_image_of_lt_det volume (deriv p) hlt).and self_mem_nhdsWithin).exists
    obtain ⟨V, hV, hd⟩ := (xy_deriv p).approximates_deriv_on_nhds (Or.inr hpos)
    refine ⟨V ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin, ?_⟩
    have hf : volume (xy '' (V ∩ S)) = 0 := measure_mono_null (image_subset_iff.mpr fun _ h ↦ h.2.1) h0
    have H := hδ (V ∩ S) xy (hd.mono_set inter_subset_left)
    rw [hf, nonpos_iff_eq_zero, mul_eq_zero] at H
    exact H.resolve_left hm.ne'
  have heq : rimSum ∘ Prod.map Circle.exp Circle.exp = Complex.measurableEquivRealProd.symm ∘ xy :=
    funext fun p ↦ by simp [← coords_sum]
  rw [heq]
  exact Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp hxy

/-- Circle version of the absolutely continuous sum law, for normalized Haar measure. -/
theorem rimSum_ac : QuasiMeasurePreserving rimSum (μ.prod μ) volume := by
  let L := volume.restrict (Ioc (-Real.pi) Real.pi)
  let c := ENNReal.ofReal (2*Real.pi)
  have hab : μ ≪ c • μ := absolutelyContinuous_smul (by simp [c, Real.pi_pos])
  have hL : L.prod L ≪ volume := by
    rw [Measure.volume_eq_prod]; exact absolutelyContinuous_restrict.prod absolutelyContinuous_restrict
  have h := (raw_sum_ac.mono_left hL).absolutelyContinuous
  rw [← Measure.map_map measurable_rimSum ((exp_mp μ).prod (exp_mp μ)).measurable,
    ((exp_mp μ).prod (exp_mp μ)).map_eq] at h
  exact ⟨measurable_rimSum, ((hab.prod hab).map measurable_rimSum).trans h⟩

/-- Conversely, a product-null family of pairs gives a planar null set of *bad sums*.
The two implications have different proofs: this direction is just the null-image property
of the smooth map in radian coordinates, without any nonsingularity condition. -/
theorem ae_all_sum_decompositions {P : Circle × Circle → Prop} (h : ∀ᵐ p ∂μ.prod μ, P p) :
    ∀ᵐ z : ℂ, ∀ u v : Circle, (u:ℂ)+(v:ℂ) = z → P (u,v) := by
  let I := Ioc (-Real.pi) Real.pi
  let c := ENNReal.ofReal (2*Real.pi)
  have hc : c • μ ≪ μ := smul_absolutelyContinuous
  have h' := (hc.prod hc).ae_le h
  have ha := ((exp_mp μ).prod (exp_mp μ)).quasiMeasurePreserving.tendsto_ae h'
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at ha
  let B := (I ×ˢ I) ∩ {q : ℝ × ℝ | ¬ P (Prod.map Circle.exp Circle.exp q)}
  have hB : volume B = 0 := by
    have H := (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mp ha
    exact measure_mono_null (t := {q | ¬(q ∈ I ×ˢ I → P (Prod.map Circle.exp Circle.exp q))})
      (fun _q hq Hgood ↦ hq.2 (Hgood hq.1)) (ae_iff.mp H)
  have hImage : volume (xy '' B) = 0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    _ (fun p _ ↦ (xy_deriv p).hasFDerivAt.differentiableAt.differentiableWithinAt) hB
  have avoid : ∀ᵐ q : ℝ × ℝ, q ∉ xy '' B := measure_eq_zero_iff_ae_notMem.mp hImage
  filter_upwards [Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.tendsto_ae avoid] with z hz
  intro u v huv
  by_contra hbad
  let p : ℝ × ℝ := ((u:ℂ).arg,(v:ℂ).arg)
  have hp : Prod.map Circle.exp Circle.exp p = (u,v) := by simp [p, Circle.exp_arg]
  apply hz
  refine ⟨p, ⟨⟨⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩,
    ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩⟩, ?_⟩, ?_⟩
  · simpa only [mem_ofPred_eq, hp] using hbad
  · rw [← coords_sum, hp, ← huv]; rfl

end R16Mask
end

/-! An everywhere anti-sixty-degree Borel binary selector, including at ties and on bad orbits. -/
noncomputable section
namespace R16Mask
open MeasureTheory Measure Filter Set
open scoped ENNReal Topology

def R : Circle := Circle.exp (Real.pi/3)

theorem R_cube : R^3 = -1 := by
  rw [R, ← Circle.exp_natCast_mul]
  rw [show ((3:ℕ):ℝ)*(Real.pi/3) = Real.pi by push_cast; ring]
  apply Circle.ext
  simp

theorem R_six : R^6 = 1 := by rw [show 6 = 3*2 by decide, pow_mul, R_cube]; simp

/-- A Borel half-circle with exactly one of each antipodal pair, including axis endpoints. -/
private def half (z : Circle) : Bool :=
  if 0 < (z:ℂ).im ∨ (z:ℂ).im = 0 ∧ 0 < (z:ℂ).re then true else false

private lemma measurable_half [MeasurableSpace Circle] [BorelSpace Circle] : Measurable half := by
  have hi : Measurable (fun z : Circle ↦ (z:ℂ).im) := by fun_prop
  have hr : Measurable (fun z : Circle ↦ (z:ℂ).re) := by fun_prop
  exact Measurable.ite ((measurableSet_lt measurable_const hi).union
    ((measurableSet_eq_fun hi measurable_const).inter (measurableSet_lt measurable_const hr)))
    measurable_const measurable_const

private lemma half_neg (z : Circle) : half (-z) = !(half z) := by
  have hz : (z:ℂ).im = 0 → (z:ℂ).re ≠ 0 := fun hi hr ↦ z.coe_ne_zero (Complex.ext hr hi)
  simp only [half, Circle.coe_neg, Complex.neg_im, Complex.neg_re]
  split_ifs <;> simp_all <;> grind

/-- Alternating sum on the six-orbit. Rotating negates this pointwise, for *every* input. -/
private def score (a : Circle → ℝ) (u : Circle) :=
  a u - a (R*u) + a (R^2*u) - a (R^3*u) + a (R^4*u) - a (R^5*u)

private lemma score_rot (a : Circle → ℝ) (u : Circle) : score a (R*u) = -score a u := by
  simp only [score, ← mul_assoc, ← pow_succ, ← pow_two, Nat.reduceAdd, R_six, one_mul]
  ring

private lemma measurable_score [MeasurableSpace Circle] [BorelSpace Circle] {a : Circle → ℝ} (ha : Measurable a) : Measurable (score a) := by
  unfold score
  fun_prop

private def chooseBit (a : Circle → ℝ) (u : Circle) : Bool :=
  if 0 < score a u then true else if score a u < 0 then false else half (u^3)

private lemma measurable_chooseBit [MeasurableSpace Circle] [BorelSpace Circle] {a : Circle → ℝ} (ha : Measurable a) : Measurable (chooseBit a) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_score ha)) measurable_const
    (Measurable.ite (measurableSet_lt (measurable_score ha) measurable_const) measurable_const
      (measurable_half.comp (by fun_prop)))

private lemma chooseBit_rot (a : Circle → ℝ) (u : Circle) : chooseBit a (R*u) = !(chooseBit a u) := by
  simp only [chooseBit, score_rot, mul_pow, R_cube, neg_one_mul, half_neg]
  rcases lt_trichotomy 0 (score a u) with h | h | h <;> simp [*] <;> linarith

/-- Exact flip implies exact antipodal complementation; neither statement has a.e. qualifiers. -/
theorem flip_neg {b : Circle → Bool} (h : ∀ t, b (R*t) = !(b t)) (t : Circle) :
    b (-t) = !(b t) := by
  have H : R*(R*(R*t)) = -t := by rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, R_cube]; simp
  rw [← H, h, h, h, Bool.not_not]

variable [MeasurableSpace Circle] [BorelSpace Circle] {μ : Measure Circle} [μ.IsMulLeftInvariant]

/-- Construct a Borel exact selector from two complementary a.e. limit weights. It actually
selects a weight at least `1/2`, including in the tie case. -/
theorem exists_selector {g : Bool → Circle → ℝ} (hm : AEStronglyMeasurable (g true) μ)
    (hcov : ∀ᵐ t ∂μ, g false t + g true t = 1)
    (hrot : ∀ i, ∀ᵐ t ∂μ, g i t + g i (R*t) ≤ 1) :
    ∃ b : Circle → Bool, Measurable b ∧ (∀ t, b (R*t) = !(b t)) ∧
      ∀ᵐ t ∂μ, 1/2 ≤ g (b t) t := by
  let a := hm.mk (g true)
  have hrepr : ∀ᵐ t ∂μ, g true t = a t := hm.ae_eq_mk
  have rot (r : Circle) {p : Circle → Prop} (h : ∀ᵐ t ∂μ, p t) : ∀ᵐ t ∂μ, p (r*t) :=
    (measurePreserving_mul_left μ r).quasiMeasurePreserving.tendsto_ae h
  have anti : ∀ᵐ t ∂μ, a (R*t) = 1 - a t := by
    filter_upwards [hcov, rot R hcov, hrot false, hrot true, hrepr, rot R hrepr] with t h₁ h₂ h₃ h₄ h₅ h₆
    linarith
  have anti' (n : ℕ) : ∀ᵐ t ∂μ, a (R^(n+1)*t) = 1 - a (R^n*t) := by
    simpa only [pow_succ', mul_assoc] using rot (R^n) anti
  have hs : ∀ᵐ t ∂μ, score a t = 6 * a t - 3 := by
    filter_upwards [anti, anti' 1, anti' 2, anti' 3, anti' 4] with t h₁ h₂ h₃ h₄ h₅
    simp only [pow_one, Nat.reduceAdd] at *
    dsimp only [score]; linarith
  refine ⟨chooseBit a, measurable_chooseBit hm.measurable_mk, chooseBit_rot a, ?_⟩
  filter_upwards [hs, hrepr, hcov] with t ht ht' ht''
  unfold chooseBit
  split_ifs with h₁ h₂
  · linarith
  · linarith
  · cases half (t^3) <;> linarith

end R16Mask
end

/-! Transport of moving-center exclusions against positive weak-limit weights. -/
noncomputable section
namespace R16Mask
open MeasureTheory Measure Filter Set
open scoped ENNReal Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

lemma Weight.fst {g : X → ℝ} (hg : Weight μ g) : Weight (μ.prod ν) (fun p ↦ g p.1) :=
  ⟨hg.meas.comp_fst, quasiMeasurePreserving_fst.tendsto_ae hg.range⟩

lemma Tests.fst [SFinite μ] [SFinite ν] {f : ℕ → X → ℝ} {g : X → ℝ}
    (ht : Tests μ f g) (hf : ∀ n, Weight μ (f n)) (hg : Weight μ g) :
    Tests (μ.prod ν) (fun n p ↦ f n p.1) (fun p ↦ g p.1) := by
  intro K hK
  have split (a : X → ℝ) (ha : Weight μ a) :
      (∫ p, a p.1*K p ∂μ.prod ν) = ∫ t, a t * (∫ v, K (t,v) ∂ν) ∂μ := by
    rw [integral_prod _ (ha.fst.pair hK)]; simp only [integral_const_mul]
  simpa only [split _ (hf _), split _ hg] using ht _ hK.integral_prod_left

/-- An a.e. exclusion follows for *every positive limiting weight*, not just a chosen one.
This works for the given representative of the color set, up to a.e. in parameter space. -/
theorem positive_exclusion [IsFiniteMeasure ν] {d : Y → ℂ} (hd : QuasiMeasurePreserving d ν volume)
    {s : Set ℂ} (hs : NullMeasurableSet s volume) {xn : ℕ → ℂ} {x : ℂ} (hx : Tendsto xn atTop (𝓝 x))
    {f : ℕ → Y → ℝ} {g : Y → ℝ} (ht : Tests ν f g) (hf : ∀ n, Weight ν (f n)) (hg : Weight ν g)
    (havoid : ∀ n, ∀ᵐ p ∂ν, 0 < f n p → xn n+d p ∉ s) : ∀ᵐ p ∂ν, 0 < g p → x+d p ∉ s := by
  let k (w : ℂ) (p : Y) := bit s (w+d p)
  have hk (w : ℂ) : Weight ν (k w) :=
    ⟨(aestronglyMeasurable_const.indicator₀ hs).comp_quasiMeasurePreserving (addDisp_qmp hd w),
      .of_forall fun p ↦ bit_bounds s (w+d p)⟩
  have hi : ∫ p, g p*k x p ∂ν = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae (hg.range.mono fun p hp ↦ mul_nonneg hp.1 (bit_bounds s _).1))
    apply le_of_tendsto_of_tendsto' (ht _ (hk x).integrable) (tendsto_translated_bit hd hs hx)
    intro n
    apply integral_mono_ae ((hf n).pair (hk x).integrable) (((hk (xn n)).integrable.sub (hk x).integrable).norm)
    filter_upwards [(hf n).range, havoid n] with p hp ha
    change f n p * bit s (x+d p) ≤ |bit s (xn n+d p) - bit s (x+d p)|
    by_cases hxp : x+d p ∈ s
    · by_cases hn : 0 < f n p
      · simpa [bit, hxp, ha hn] using hp.2
      · have he : f n p = 0 := le_antisymm (le_of_not_gt hn) hp.1
        simp [he, abs_nonneg]
    · simp [bit, hxp]
  have zero := (integral_eq_zero_iff_of_nonneg_ae
    (hg.range.mono fun p hp ↦ mul_nonneg hp.1 (bit_bounds s (x+d p)).1) (hg.pair (hk x).integrable)).mp hi
  filter_upwards [zero] with p hp
  intro hpos hin
  change g p * bit s (x+d p) = 0 at hp
  simp [bit, hin, hpos.ne'] at hp

end R16Mask
end

/-! # An exact binary mask, but not a completed plane coloring

The same representative `c` is used at all centers and in every conclusion. Only the
two tested color fibers have to be area-null-measurable. Arclength profiles may merely
converge weakly; in particular they need not limit to a binary function. -/
noncomputable section
namespace R16Mask
open MeasureTheory Measure Filter Set
open scoped ENNReal Topology
variable [mCircle : MeasurableSpace Circle] [BorelSpace Circle]
variable {κ : Type*} {μ : Measure Circle} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- Opposite-sign sums as an ordinary set, not a quotient modulo null sets. -/
def oppositeSums (b : Circle → Bool) : Set ℂ :=
  {z | ∃ u v : Circle, (u:ℂ)+(v:ℂ) = z ∧ b u ≠ b v}

/-- Exact mask geometry and exclusions on the unchanged plane representative. -/
structure BinaryRim (μ : Measure Circle) (g : Bool → Circle → ℝ)
    (c : ℂ → κ) (hue : Bool → κ) (x : ℂ) (b : Circle → Bool) : Prop where
  measurable : Measurable b
  flip : ∀ u, b (R*u) = !(b u)
  selected : ∀ᵐ u ∂μ, 1/2 ≤ g (b u) u
  pairAvoids : ∀ᵐ p ∂μ.prod μ, c (x+rimSum p) ≠ hue (b p.1) ∧ c (x+rimSum p) ≠ hue (b p.2)
  oppositeAvoids : ∀ᵐ z : ℂ, z ∈ oppositeSums b → ∀ i, c (x+z) ≠ hue i

/-- Limit transport for the two (or any one of the) designated hues. The hypothesis is on
only the first endpoint; the conclusion includes both endpoints. -/
theorem positive_rim_exclusions {xn : ℕ → ℂ} {x : ℂ} (hx : Tendsto xn atTop (𝓝 x))
    {s : Set ℂ} (hs : NullMeasurableSet s volume) {f : ℕ → Circle → ℝ} {g : Circle → ℝ}
    (hf : ∀ n, Weight μ (f n)) (hg : Weight μ g) (ht : Tests μ f g)
    (havoid : ∀ n, ∀ᵐ p ∂μ.prod μ, 0 < f n p.1 → xn n+rimSum p ∉ s) :
    ∀ᵐ p ∂μ.prod μ, 0 < g p.1 ∨ 0 < g p.2 → x+rimSum p ∉ s := by
  have H := positive_exclusion (rimSum_ac μ) hs hx (ht.fst hf hg) (fun n ↦ (hf n).fst) hg.fst havoid
  have H' := (measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.tendsto_ae H
  filter_upwards [H,H'] with p hp hswap
  rintro (h | h)
  · exact hp h
  · simpa only [rimSum, Prod.fst_swap, Prod.snd_swap, add_comm (p.2:ℂ)] using hswap h

/-- Weighted form: same-direction and sixty-degree disjointness only enter as linear
inequalities; approximate coverage only enters as convergence of the total mass. -/
theorem exists_binary_of_weights {f : Bool → ℕ → Circle → ℝ} {g : Bool → Circle → ℝ}
    (hf : ∀ i n, Weight μ (f i n)) (hg : ∀ i, Weight μ (g i)) (ht : ∀ i, Tests μ (f i) (g i))
    (hsame : ∀ n, ∀ᵐ t ∂μ, f false n t + f true n t ≤ 1)
    (hcover : Tendsto (fun n ↦ ∫ t, f false n t + f true n t ∂μ) atTop (𝓝 (μ.real univ)))
    (hrot : ∀ i n, ∀ᵐ t ∂μ, f i n t + f i n (R*t) ≤ 1)
    {xn : ℕ → ℂ} {x : ℂ} (hx : Tendsto xn atTop (𝓝 x)) {c : ℂ → κ} {hue : Bool → κ}
    (hc : ∀ i, NullMeasurableSet {z | c z = hue i} volume)
    (havoid : ∀ i n, ∀ᵐ p ∂μ.prod μ, 0 < f i n p.1 → c (xn n+rimSum p) ≠ hue i) :
    ∃ b : Circle → Bool, BinaryRim μ g c hue x b := by
  have hcov := ae_cover_of_tests hf hg ht hsame hcover
  obtain ⟨b,hm,hR,hb⟩ := exists_selector (hg true).meas hcov fun i ↦
    ae_rot_le_one (hf i) (hg i) (ht i) R (hrot i)
  have ha : ∀ᵐ p ∂μ.prod μ, ∀ i, 0 < g i p.1 ∨ 0 < g i p.2 → c (x+rimSum p) ≠ hue i :=
    ae_all_iff.mpr fun i ↦ positive_rim_exclusions hx (hc i) (hf i) (hg i) (ht i) (havoid i)
  have hpair : ∀ᵐ p ∂μ.prod μ, c (x+rimSum p) ≠ hue (b p.1) ∧ c (x+rimSum p) ≠ hue (b p.2) := by
    filter_upwards [ha, quasiMeasurePreserving_fst.tendsto_ae hb,
      quasiMeasurePreserving_snd.tendsto_ae hb] with p hp hu hv
    exact ⟨hp _ (.inl (lt_of_lt_of_le (by norm_num) hu)), hp _ (.inr (lt_of_lt_of_le (by norm_num) hv))⟩
  refine ⟨b, hm, hR, hb, hpair, ?_⟩
  filter_upwards [ae_all_sum_decompositions μ hpair] with z hz
  rintro ⟨u,v,huv,hbuv⟩ i
  have H := hz u v huv
  change c (x+((u:ℂ)+(v:ℂ))) ≠ hue (b u) ∧ c (x+((u:ℂ)+(v:ℂ))) ≠ hue (b v) at H
  rw [huv] at H
  cases h₁ : b u <;> cases h₂ : b v <;> cases i <;> simp_all

omit mCircle [BorelSpace Circle] in
private lemma weight_bit {T : Type*} [MeasurableSpace T] {ν : Measure T} {A : Set T}
    (hA : NullMeasurableSet A ν) : Weight ν (bit A) :=
  ⟨aestronglyMeasurable_const.indicator₀ hA, .of_forall (bit_bounds A)⟩

omit mCircle [BorelSpace Circle] in
/-- Any two disjoint indicators have sum ≤ 1. -/
private lemma bit_add_le {T : Type*} {A B : Set T} {u v : T} (h : u ∈ A → v ∉ B) : bit A u + bit B v ≤ 1 := by
  by_cases hu : u ∈ A
  · simp [bit,hu,h hu]
  · simp [bit,hu]; exact (bit_bounds B v).2

/-- Main concrete interface: indicator masks can be merely null measurable, may leave holes
of positive measure at every stage, and may have ties or oscillate on the extracted limit.
No second-coordinate exclusions are required as input. `Tests` is definitionally p6's. -/
theorem exists_binary_of_masks {A : Bool → ℕ → Set Circle} (hA : ∀ i n, NullMeasurableSet (A i n) μ)
    (hdisj : ∀ n, ∀ᵐ t ∂μ, t ∈ A false n → t ∉ A true n)
    (hholes : Tendsto (fun n ↦ μ ((A false n ∪ A true n)ᶜ)) atTop (𝓝 0))
    (hrot : ∀ i n, ∀ᵐ t ∂μ, t ∈ A i n → R*t ∉ A i n)
    {g : Bool → Circle → ℝ} (hg : ∀ i, Weight μ (g i)) (ht : ∀ i, Tests μ (fun n ↦ bit (A i n)) (g i))
    {xn : ℕ → ℂ} {x : ℂ} (hx : Tendsto xn atTop (𝓝 x)) {c : ℂ → κ} {hue : Bool → κ}
    (hc : ∀ i, NullMeasurableSet {z | c z = hue i} volume)
    (havoid : ∀ i n, ∀ᵐ p ∂μ.prod μ, p.1 ∈ A i n → c (xn n+rimSum p) ≠ hue i) :
    ∃ b : Circle → Bool, BinaryRim μ g c hue x b := by
  refine exists_binary_of_weights (fun i n ↦ weight_bit (hA i n)) hg ht
    (fun n ↦ (hdisj n).mono fun _ h ↦ bit_add_le h) ?_
    (fun i n ↦ (hrot i n).mono fun _ h ↦ bit_add_le h) hx hc ?_
  · have hz : Tendsto (fun n ↦ μ.real (A false n ∪ A true n)ᶜ) atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hholes
    have H := (tendsto_const_nhds (x := μ.real univ)).sub hz
    rw [sub_zero] at H
    refine H.congr (fun n ↦ ?_)
    have hu := (hA false n).union (hA true n)
    rw [measureReal_compl₀ hu, sub_sub_cancel]
    rw [← show (∫ t, bit (A false n ∪ A true n) t ∂μ) = μ.real (A false n ∪ A true n) by
      simp [bit, integral_indicator₀ hu]]
    apply integral_congr_ae
    filter_upwards [hdisj n] with t h
    by_cases h₁ : t ∈ A false n <;> by_cases h₂ : t ∈ A true n <;> simp_all [bit]
  · intro i n; filter_upwards [havoid i n] with p hp
    intro h; apply hp
    by_contra hn; simp [bit,hn] at h

end R16Mask
end

/-! Opposite-sign sums as a difference set, and a conull three-color consequence.
No pointwise completion on the exceptional set is asserted. -/
noncomputable section
namespace R16Mask
open MeasureTheory Measure Set Filter
open scoped ENNReal Topology Pointwise

/-- Chords formed from two positive directions. -/
def positiveDiffs (b : Circle → Bool) : Set ℂ :=
  {z | ∃ u v : Circle, b u = true ∧ b v = true ∧ (u:ℂ)-(v:ℂ) = z}

/-- Equality of the *actual sets*, including at zero, does not justify pointwise claims
about the plane hues there. -/
theorem oppositeSums_eq_positiveDiffs {b : Circle → Bool} (h : ∀ u, b (R*u) = !(b u)) :
    oppositeSums b = positiveDiffs b := by
  ext z; constructor
  · rintro ⟨u,v,huv,hne⟩
    cases hu : b u
    · have hv : b v = true := by cases H : b v <;> simp_all
      exact ⟨v,-u,hv,by simp [flip_neg h,hu], by simpa [sub_neg_eq_add,add_comm] using huv⟩
    · have hv : b v = false := by cases H : b v <;> simp_all
      exact ⟨u,-v,hu,by simp [flip_neg h,hv], by simpa using huv⟩
  · rintro ⟨u,v,hu,hv,huv⟩
    exact ⟨u,-v,by simpa [sub_eq_add_neg] using huv, by simp [flip_neg h,hu,hv]⟩

variable [MeasurableSpace Circle] {μ : Measure Circle}

/-- For two distinct designated hues of a proper five-coloring, the original colors,
reindexed, already give an a.e.-measurable proper three-coloring on the complement of
one Borel area-null set in the opposite-sum domain. No values on its null remainder are
claimed proper. `e` records the three original hues at *every* retained point. -/
theorem BinaryRim.conull_threeColor {g : Bool → Circle → ℝ} {c : ℂ → Fin 5} {hue : Bool → Fin 5}
    {x : ℂ} {b : Circle → Bool} (H : BinaryRim μ g c hue x b) (hinj : Function.Injective hue)
    (hc : AEMeasurable c volume) (hprop : ∀ z w : ℂ, dist z w = 1 → c z ≠ c w) :
    ∃ (N : Set ℂ) (e : Fin 3 ↪ Fin 5) (d : ℂ → Fin 3),
      MeasurableSet N ∧ volume N = 0 ∧ AEMeasurable d volume ∧
      (∀ j i, e j ≠ hue i) ∧
      (∀ z ∈ oppositeSums b \ N, e (d z) = c (x+z)) ∧
      ∀ z ∈ oppositeSums b \ N, ∀ w ∈ oppositeSums b \ N, dist z w = 1 → d z ≠ d w := by
  classical
  let S : Set (Fin 5) := (range hue)ᶜ
  have hcard : Fintype.card S = 3 := by
    dsimp only [S]
    rw [Fintype.card_compl_set, Set.card_range_of_injective hinj]
    decide
  let eqv := Fintype.equivFinOfCardEq hcard
  let e : Fin 3 ↪ Fin 5 := eqv.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let recode : Fin 5 → Fin 3 := fun i ↦ if hi : i ∈ S then eqv ⟨i,hi⟩ else 0
  have decode (i : Fin 5) (hi : i ∈ S) : e (recode i) = i := by simp [e,recode,hi]
  let d : ℂ → Fin 3 := fun z ↦ recode (c (x+z))
  have hd : AEMeasurable d volume := (measurable_of_countable recode).comp_aemeasurable
    (hc.comp_quasiMeasurePreserving (measurePreserving_add_left volume x).quasiMeasurePreserving)
  obtain ⟨N,hNsub,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp H.oppositeAvoids)
  have hexact (z : ℂ) (hz : z ∈ oppositeSums b \ N) : e (d z) = c (x+z) := by
    apply decode
    rintro ⟨i,hi⟩
    apply hz.2; apply hNsub; exact fun h ↦ h hz.1 i hi.symm
  refine ⟨N,e,d,hNm,hN0,hd,?_,hexact,?_⟩
  · intro j i hi; exact (eqv.symm j).2 ⟨i,hi.symm⟩
  · intro z hz w hw hzw h
    apply hprop (x+z) (x+w) (by simpa using hzw)
    rw [← hexact z hz, ← hexact w hw, h]

end R16Mask
end

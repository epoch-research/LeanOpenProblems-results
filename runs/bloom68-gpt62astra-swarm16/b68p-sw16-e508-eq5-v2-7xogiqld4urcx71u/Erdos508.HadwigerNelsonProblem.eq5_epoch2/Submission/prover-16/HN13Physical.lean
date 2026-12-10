import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Submission.HN5.PanelAdapters

/-!
# Physical root and annular profiles for unit-distance exclusion

All indicators refer to the actual color class, not its Borel representative.
The angular coordinate comes first; its measure on `(-π, π]` is not normalized.
Absolute continuity below is for **joint** parameter measures, not for a single circle.
The annulus bound uses the polar-coordinate argument of the fixed Radon estimates;
all proofs here use Mathlib alone.
-/

noncomputable section

namespace HN13Physical

open Set MeasureTheory MeasureTheory.Measure Filter
open scoped Classical ENNReal Real

def cis (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

def angleSet : Set ℝ := Ioc (-Real.pi) Real.pi

def cylinder (R : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict angleSet).prod (volume.restrict (Icc (-R) R))

instance (R : ℝ) : IsFiniteMeasure (cylinder R) := by
  unfold cylinder angleSet
  infer_instance

def rootPoint (b : ℂ) (ε : ℝ) (z : ℂ) : ℂ := b + (ε : ℂ) * z

def annulus (ε : ℝ) (p : ℝ × ℝ) : ℂ := ((1 + ε * p.2 : ℝ) : ℂ) * cis p.1

def s (b : ℂ) (ε θ r : ℝ) : ℂ := b + annulus ε (θ, r)

/-- The raw, zero-extended root profile. -/
def u (b : ℂ) (ε : ℝ) (S : Set ℂ) (z : ℂ) : ℝ :=
  if z ∈ Metric.closedBall 0 1 ∧ rootPoint b ε z ∈ S then 1 else 0

/-- The raw annular profile, with `p = (θ, r)`. -/
def h (b : ℂ) (ε : ℝ) (S : Set ℂ) (p : ℝ × ℝ) : ℝ :=
  if s b ε p.1 p.2 ∈ S then 1 else 0

def curvedSample (ε : ℝ) (x : (ℝ × ℝ) × ℝ) : ℂ :=
  (annulus ε x.1 - cis x.2) / (ε : ℂ)

def curved (ε : ℝ) (f : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ε⁻¹ * ∫ a in angleSet, f (curvedSample ε (p, a))

def UnitIndependent (S : Set ℂ) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

@[fun_prop] theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

@[fun_prop] theorem continuous_annulus (ε : ℝ) : Continuous (annulus ε) := by
  unfold annulus; fun_prop

/-! ## Physical pullbacks of plane-null sets -/

theorem quasiMeasurePreserving_rootPoint (b : ℂ) {ε : ℝ} (he : ε ≠ 0) :
    QuasiMeasurePreserving (rootPoint b ε) volume volume := by
  unfold rootPoint
  simpa only [Function.comp_def, Complex.real_smul] using
    (measurePreserving_add_left (volume : Measure ℂ) b).quasiMeasurePreserving.comp
      (quasiMeasurePreserving_smul volume he)

/-- Polar change of variables in angle-first order. The Jacobian `ofReal t` is zero for `t ≤ 0`. -/
private theorem polar_mass {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ θ in angleSet, ∫⁻ t : ℝ, ENNReal.ofReal t * F ((t : ℂ) * cis θ)) = ∫⁻ z : ℂ, F z := by
  let W := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F ((p.1 : ℂ) * cis p.2)
  have hW : Measurable W := by dsimp [W]; fun_prop
  have hpos (θ : ℝ) : (∫⁻ t in Ioi 0, W (t, θ)) = ∫⁻ t, W (t, θ) := by
    apply setLIntegral_eq_of_support_subset
    intro t ht
    by_contra hn
    apply ht
    have ht0 : t ≤ 0 := le_of_not_gt hn
    simp [W, ENNReal.ofReal_eq_zero.mpr ht0]
  change (∫⁻ θ in angleSet, ∫⁻ t, W (t, θ)) = _
  simp_rw [← hpos]
  rw [angleSet, ← restrict_Ioo_eq_restrict_Ioc, ← setLIntegral_prod_symm W hW.aemeasurable]
  convert! Complex.lintegral_comp_polarCoord_symm F using 1
  simp only [polarCoord_target, Complex.polarCoord_symm_apply, Complex.ofReal_cos,
    Complex.ofReal_sin, smul_eq_mul, cis, Complex.exp_mul_I, W]
  rfl

private theorem affine_radial_mass {ε : ℝ} (he : 0 < ε) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ r : ℝ, G (1 + ε * r)) = ENNReal.ofReal ε⁻¹ * ∫⁻ t, G t := by
  have hG' : Measurable (fun t : ℝ => G (1 + t)) := hG.comp (by fun_prop)
  rw [← lintegral_map hG' (measurable_const_mul ε), Real.map_volume_mul_left he.ne',
    lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr he), lintegral_add_left_eq_self]

/-- On the cylinder `t = 1 + ε*r ≥ 1/2`, so the reciprocal radial Jacobian costs at most `2`. -/
private theorem annulus_mass_le {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (annulus ε p) ∂cylinder R) ≤ ENNReal.ofReal (2 * ε⁻¹) * ∫⁻ z : ℂ, F z := by
  let W := fun (θ t : ℝ) => ENNReal.ofReal t * F ((t : ℂ) * cis θ)
  have hW (θ : ℝ) : Measurable (W θ) := by dsimp [W]; fun_prop
  have bound (θ : ℝ) : (∫⁻ r in Icc (-R) R, F (annulus ε (θ, r))) ≤
      ENNReal.ofReal (2 * ε⁻¹) * ∫⁻ t, W θ t := by
    calc
      _ ≤ ∫⁻ r in Icc (-R) R, ENNReal.ofReal 2 * W θ (1 + ε * r) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with r hr
        have hr' := mul_le_mul_of_nonneg_left hr.1 he.le
        have hrad : 1 ≤ 2 * (1 + ε * r) := by nlinarith
        have hc : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (1 + ε * r) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hrad
        dsimp [W, annulus]
        rw [← mul_assoc]
        exact le_mul_of_one_le_left' hc
      _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal 2 * W θ (1 + ε * r) := setLIntegral_le_lintegral _ _
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, affine_radial_mass he (hW θ),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  rw [cylinder, lintegral_prod _ (by fun_prop)]
  calc
    _ ≤ ∫⁻ θ in angleSet, ENNReal.ofReal (2 * ε⁻¹) * ∫⁻ t, W θ t := lintegral_mono bound
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, polar_mass hF]

/-- Quantitative absolute continuity of the two-dimensional annular sampling law. -/
theorem annulus_map_le {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2) :
    (cylinder R).map (annulus ε) ≤ ENNReal.ofReal (2 * ε⁻¹) • (volume : Measure ℂ) := by
  refine Measure.le_iff.mpr fun A hA => ?_
  have hm : Measurable (A.indicator (fun _ : ℂ => (1 : ℝ≥0∞))) := measurable_const.indicator hA
  have hb := annulus_mass_le he hsmall hm
  rw [← lintegral_map hm (continuous_annulus ε).measurable, lintegral_indicator_const hA,
    lintegral_indicator_const hA, one_mul, one_mul] at hb
  exact hb

/-- Absolute continuity at an arbitrary physical center. Both angle and radial offset vary. -/
theorem quasiMeasurePreserving_s (b : ℂ) {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ => s b ε p.1 p.2) (cylinder R) volume :=
  (measurePreserving_add_left volume b).quasiMeasurePreserving.comp
    ⟨(continuous_annulus ε).measurable, absolutelyContinuous_of_le_smul (annulus_map_le he hsmall)⟩

/-! ## Measurability and pointwise partition laws for the raw profiles -/

private theorem nullMeasurable_rootSet (b : ℂ) {ε : ℝ} (he : ε ≠ 0) {S : Set ℂ}
    (hS : NullMeasurableSet S volume) :
    NullMeasurableSet (Metric.closedBall 0 1 ∩ rootPoint b ε ⁻¹' S) volume :=
  Metric.isClosed_closedBall.measurableSet.nullMeasurableSet.inter
    (hS.preimage (quasiMeasurePreserving_rootPoint b he))

private theorem u_eq_indicator (b : ℂ) (ε : ℝ) (S : Set ℂ) :
    u b ε S = (Metric.closedBall 0 1 ∩ rootPoint b ε ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
  funext z
  simp only [u, Set.indicator_apply, mem_inter_iff, mem_preimage]

private theorem h_eq_indicator (b : ℂ) (ε : ℝ) (S : Set ℂ) :
    h b ε S = ((fun p : ℝ × ℝ => s b ε p.1 p.2) ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
  funext p
  simp only [h, Set.indicator_apply, mem_preimage]

/-- For Borel colors the profiles are Borel, without any scale restriction. -/
theorem measurable_u (b : ℂ) (ε : ℝ) {S : Set ℂ} (hS : MeasurableSet S) : Measurable (u b ε S) := by
  rw [u_eq_indicator]
  exact measurable_const.indicator (Metric.isClosed_closedBall.measurableSet.inter
    (hS.preimage (by unfold rootPoint; fun_prop)))

theorem measurable_h (b : ℂ) (ε : ℝ) {S : Set ℂ} (hS : MeasurableSet S) : Measurable (h b ε S) := by
  rw [h_eq_indicator]
  exact measurable_const.indicator (hS.preimage (by unfold s; fun_prop))

theorem aestronglyMeasurable_u (b : ℂ) {ε : ℝ} (he : 0 < ε) {S : Set ℂ}
    (hS : NullMeasurableSet S volume) : AEStronglyMeasurable (u b ε S) volume := by
  rw [u_eq_indicator]
  exact aestronglyMeasurable_const.indicator₀ (nullMeasurable_rootSet b he.ne' hS)

theorem aestronglyMeasurable_h (b : ℂ) {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {S : Set ℂ} (hS : NullMeasurableSet S volume) : AEStronglyMeasurable (h b ε S) (cylinder R) := by
  rw [h_eq_indicator]
  exact aestronglyMeasurable_const.indicator₀ (hS.preimage (quasiMeasurePreserving_s b he hsmall))

theorem u_mem_Icc (b : ℂ) (ε : ℝ) (S : Set ℂ) (z : ℂ) : u b ε S z ∈ Icc 0 1 := by
  unfold u; split <;> simp

theorem h_mem_Icc (b : ℂ) (ε : ℝ) (S : Set ℂ) (p : ℝ × ℝ) : h b ε S p ∈ Icc 0 1 := by
  unfold h; split <;> simp

theorem support_u_subset (b : ℂ) (ε : ℝ) (S : Set ℂ) :
    Function.support (u b ε S) ⊆ Metric.closedBall 0 1 := by
  intro z hz
  by_contra hn
  exact hz (by simp [u, hn])

theorem integrable_u (b : ℂ) {ε : ℝ} (he : 0 < ε) {S : Set ℂ} (hS : NullMeasurableSet S volume) :
    Integrable (u b ε S) volume := by
  rw [u_eq_indicator]
  apply IntegrableOn.integrable_indicator₀ _ (nullMeasurable_rootSet b he.ne' hS)
  exact integrableOn_const ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne

theorem integrable_h (b : ℂ) {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {S : Set ℂ} (hS : NullMeasurableSet S volume) : Integrable (h b ε S) (cylinder R) := by
  refine (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_h b he hsmall hS) ?_
  apply ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (h_mem_Icc b ε S p).1]
  exact (h_mem_Icc ..).2

private theorem sum_unique {ι : Type*} [Fintype ι] {P : ι → Prop} (hP : ∃! i, P i) :
    (∑ i, if P i then (1 : ℝ) else 0) = 1 := by
  obtain ⟨i, hi, hu⟩ := hP
  rw [Finset.sum_eq_single i]
  · exact if_pos hi
  · intro j _ hji; exact if_neg fun hj => hji (hu j hj)
  · simp

/-- On the root disk the sum is one; off the disk the zero extension sums to zero. -/
theorem sum_u {ι : Type*} [Fintype ι] {C : ι → Set ℂ} (hpart : ∀ x, ∃! i, x ∈ C i)
    (b : ℂ) (ε : ℝ) (z : ℂ) :
    (∑ i, u b ε (C i) z) = if z ∈ Metric.closedBall 0 1 then 1 else 0 := by
  by_cases hz : z ∈ Metric.closedBall 0 1
  · simpa only [u, hz, true_and, if_true] using sum_unique (hpart (rootPoint b ε z))
  · simp [u, hz]

theorem sum_h {ι : Type*} [Fintype ι] {C : ι → Set ℂ} (hpart : ∀ x, ∃! i, x ∈ C i)
    (b : ℂ) (ε : ℝ) (p : ℝ × ℝ) : (∑ i, h b ε (C i) p) = 1 :=
  sum_unique (hpart (s b ε p.1 p.2))

/-! ## Exact physical exclusion, before choosing representatives -/

/-- The two *physical* points are exactly one unit apart for every parameter and every angle. -/
theorem dist_s_rootPoint_curvedSample (b : ℂ) {ε : ℝ} (he : ε ≠ 0) (p : ℝ × ℝ) (a : ℝ) :
    dist (s b ε p.1 p.2) (rootPoint b ε (curvedSample ε (p, a))) = 1 := by
  change dist (b + annulus ε p) (b + (ε : ℂ) * ((annulus ε p - cis a) / (ε : ℂ))) = 1
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he), dist_eq_norm, add_sub_add_left_eq_sub,
    sub_sub_cancel]
  exact Complex.norm_exp_ofReal_mul_I a

theorem u_curvedSample_eq_zero (b : ℂ) {ε : ℝ} (he : ε ≠ 0) {S : Set ℂ}
    (hind : UnitIndependent S) {p : ℝ × ℝ} (hp : s b ε p.1 p.2 ∈ S) (a : ℝ) :
    u b ε S (curvedSample ε (p, a)) = 0 := by
  apply if_neg
  rintro ⟨_, hz⟩
  exact hind _ hp _ hz (dist_s_rootPoint_curvedSample b he p a)

/-- Pointwise, with no measurability assumption and no restriction on `p`. -/
theorem h_mul_curved_u (b : ℂ) {ε : ℝ} (he : 0 < ε) {S : Set ℂ} (hind : UnitIndependent S)
    (p : ℝ × ℝ) : h b ε S p * curved ε (u b ε S) p = 0 := by
  by_cases hp : s b ε p.1 p.2 ∈ S
  · simp [h, hp, curved, u_curvedSample_eq_zero b he.ne' hind hp]
  · simp [h, hp]

/-! ## Transfer to arbitrary a.e. versions -/

/-- For fixed integration angle `a`, the sampled point is a dilation of the annulus translated
by `-cis a`. Thus the joint map is nonsingular; no trace of a plane-a.e. identity on a fixed
circle is needed. -/
theorem quasiMeasurePreserving_curvedSample {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2) :
    QuasiMeasurePreserving (curvedSample ε) ((cylinder R).prod (volume.restrict angleSet)) volume := by
  refine QuasiMeasurePreserving.prod_of_left (by unfold curvedSample; fun_prop) (ae_of_all _ fun a => ?_)
  have hfix := (quasiMeasurePreserving_smul (volume : Measure ℂ) (inv_ne_zero he.ne')).comp
    (quasiMeasurePreserving_s (-cis a) he hsmall)
  simpa only [curvedSample, s, Function.comp_def, Complex.real_smul, Complex.ofReal_inv,
    div_eq_inv_mul, sub_eq_add_neg, add_comm, Prod.mk.eta] using hfix

/-- The minimal joint AC hypothesis for changing an input representative under `curved`. -/
theorem curved_congr_ae_of_quasiMeasurePreserving {ε R : ℝ}
    (hq : QuasiMeasurePreserving (curvedSample ε) ((cylinder R).prod (volume.restrict angleSet)) volume)
    {f g : ℂ → ℝ} (hfg : f =ᵐ[volume] g) : curved ε f =ᵐ[cylinder R] curved ε g := by
  filter_upwards [ae_ae_of_ae_prod (hq.ae_eq hfg)] with p hp
  exact congrArg (ε⁻¹ * ·) (integral_congr_ae hp)

/-- In particular this applies to *any* Borel representatives. Only the a.e. equalities are
needed for the replacements: unit independence is imposed on the original set `S`. -/
theorem exclusion_ae (b : ℂ) {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {S : Set ℂ} (hind : UnitIndependent S) {U : ℂ → ℝ} {H : ℝ × ℝ → ℝ}
    (hU : U =ᵐ[volume] u b ε S) (hH : H =ᵐ[cylinder R] h b ε S) :
    ∀ᵐ p ∂cylinder R, H p * curved ε U p = 0 := by
  filter_upwards [hH, curved_congr_ae_of_quasiMeasurePreserving
    (quasiMeasurePreserving_curvedSample he hsmall) hU] with p hp hc
  rw [hp, hc]
  exact h_mul_curved_u b he hind p

/-- A single Borel subset gives 0/1 representatives at every admissible center and scale.
In particular, the representative `u b ε T` is still supported pointwise on the disk.
For a whole partition, the sum identities concern the original colors; removing null
sets from colors need not leave a pointwise partition. -/
theorem exists_borel_core {S : Set ℂ} (hS : NullMeasurableSet S volume) :
    ∃ T ⊆ S, MeasurableSet T ∧ T =ᵐ[volume] S ∧ ∀ (b : ℂ) {ε R : ℝ}, 0 < ε → ε * R ≤ 1 / 2 →
      u b ε T =ᵐ[volume] u b ε S ∧ h b ε T =ᵐ[cylinder R] h b ε S := by
  obtain ⟨T, hsub, hT, hTS⟩ := hS.exists_measurable_subset_ae_eq
  refine ⟨T, hsub, hT, hTS, fun b {ε R} he hsmall => ⟨?_, ?_⟩⟩
  · filter_upwards [(quasiMeasurePreserving_rootPoint b he.ne').ae_eq hTS] with z hz
    change (rootPoint b ε z ∈ T) = (rootPoint b ε z ∈ S) at hz
    simp only [u, hz]
  · filter_upwards [(quasiMeasurePreserving_s b he hsmall).ae_eq hTS] with p hp
    change (s b ε p.1 p.2 ∈ T) = (s b ε p.1 p.2 ∈ S) at hp
    simp only [h, hp]

/-! ## Area normalization of the disk profile -/

theorem rootPoint_mem_closedBall (b : ℂ) {ε : ℝ} (he : 0 < ε) (z : ℂ) :
    rootPoint b ε z ∈ Metric.closedBall b ε ↔ z ∈ Metric.closedBall 0 1 := by
  rw [rootPoint, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg he.le, mem_closedBall_zero_iff]
  simpa only [mul_one] using (mul_le_mul_iff_right₀ (b := ‖z‖) (c := 1) he)

/-- Physical area divided by the area scale `ε²` (no normalization by `π`). -/
theorem integral_u_eq_area_div_sq (b : ℂ) {ε : ℝ} (he : 0 < ε) {S : Set ℂ}
    (hS : NullMeasurableSet S volume) :
    (∫ z, u b ε S z) = volume.real (S ∩ Metric.closedBall b ε) / ε ^ 2 := by
  let A := S ∩ Metric.closedBall b ε
  let f := A.indicator (fun _ : ℂ => (1 : ℝ))
  have hA : NullMeasurableSet A volume := hS.inter Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  have hf : (∫ z, f z) = volume.real A := by
    dsimp only [f]
    rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_one]
  calc
    (∫ z, u b ε S z) = ∫ z : ℂ, f (b + ε • z) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change u b ε S z = f (b + ε • z)
      rw [Complex.real_smul]
      change u b ε S z = f (rootPoint b ε z)
      simp only [u, f, A, Set.indicator_apply, mem_inter_iff, rootPoint_mem_closedBall b he, and_comm]
    _ = (ε ^ Module.finrank ℝ ℂ)⁻¹ • ∫ z : ℂ, f (b + z) :=
      integral_comp_smul_of_nonneg volume (fun z : ℂ => f (b + z)) ε (hR := he.le)
    _ = _ := by rw [Complex.finrank_real_complex, integral_add_left_eq_self, hf, smul_eq_mul, div_eq_inv_mul]

end HN13Physical

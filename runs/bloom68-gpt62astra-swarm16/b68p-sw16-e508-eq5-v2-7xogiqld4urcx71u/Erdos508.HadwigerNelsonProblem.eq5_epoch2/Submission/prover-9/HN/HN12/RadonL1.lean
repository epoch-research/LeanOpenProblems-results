import Submission.HN.HN12.RadonDefs

/-!
# Uniform `L¹` estimates for thin circular averages

The basic estimates are domination statements for the pushforwards of the *joint*
parameter measures. In particular, they control the integral over the sampling
variable even when the input has only an a.e. measurable representative. There is
no assertion about restricting a plane-a.e. identity to an individual circle/line.
-/

noncomputable section

namespace HNFixedRadon
open Set MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Real

/-- The point in the input plane sampled by the curved average. -/
def curvedSample (ε : ℝ) (x : (ℝ × ℝ) × ℝ) : ℂ :=
  (((1 + ε * x.1.2 : ℝ) : ℂ) * cis x.1.1 - cis x.2) / (ε : ℂ)

/-- The point in the input plane sampled by the flat average. -/
def flatSample (x : (ℝ × ℝ) × ℝ) : ℂ :=
  cis x.1.1 * ((x.1.2 : ℂ) - Complex.I * (x.2 : ℂ))

@[fun_prop] theorem continuous_curvedSample (ε : ℝ) : Continuous (curvedSample ε) := by
  unfold curvedSample cis
  fun_prop

@[fun_prop] theorem continuous_flatSample : Continuous flatSample := by
  unfold flatSample cis
  fun_prop

private lemma angle_mass : volume angleSet = ENNReal.ofReal (2 * π) := by
  rw [angleSet, Real.volume_Ioc]
  congr 1; ring

/-! ## Change of variables for the curved sampling measure -/

/-- In angle-first order; `ofReal t` vanishes on the nonpositive half-line. -/
private lemma polar_mass {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ θ in angleSet, ∫⁻ t : ℝ, ENNReal.ofReal t * F ((t : ℂ) * cis θ)) =
      ∫⁻ z : ℂ, F z := by
  let W := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F ((p.1 : ℂ) * cis p.2)
  have hW : Measurable W := by dsimp [W, cis]; fun_prop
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
  convert Complex.lintegral_comp_polarCoord_symm F using 1
  simp only [polarCoord_target, Complex.polarCoord_symm_apply, Complex.ofReal_cos,
    Complex.ofReal_sin, smul_eq_mul, cis, Complex.exp_mul_I, W]
  rfl

private lemma affine_radial_mass {ε : ℝ} (he : 0 < ε) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ r : ℝ, G (1 + ε * r)) = ENNReal.ofReal ε⁻¹ * ∫⁻ t, G t := by
  have h : Measurable (fun t : ℝ => G (1 + t)) := hG.comp (by fun_prop)
  rw [← lintegral_map h (measurable_const_mul ε), Real.map_volume_mul_left he.ne',
    lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr he),
    lintegral_add_left_eq_self]

/-- Bounding the reciprocal radial Jacobian by `2` on the cylinder. -/
private lemma annulus_mass_le {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : ℝ × ℝ, F (((1 + ε * p.2 : ℝ) : ℂ) * cis p.1) ∂cylinder R) ≤
      ENNReal.ofReal (2 * ε⁻¹) * ∫⁻ z : ℂ, F z := by
  let W := fun (θ t : ℝ) => ENNReal.ofReal t * F ((t : ℂ) * cis θ)
  have hW (θ : ℝ) : Measurable (W θ) := by dsimp [W]; fun_prop
  have bound (θ : ℝ) : (∫⁻ r in Icc (-R) R, F (((1 + ε * r : ℝ) : ℂ) * cis θ)) ≤
      ENNReal.ofReal (2 * ε⁻¹) * ∫⁻ t, W θ t := by
    calc
      _ ≤ ∫⁻ r in Icc (-R) R, ENNReal.ofReal 2 * W θ (1 + ε * r) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
          with r hr
        have hr' := mul_le_mul_of_nonneg_left hr.1 he.le
        have hrad : 1 ≤ 2 * (1 + ε * r) := by nlinarith
        have hcoef : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (1 + ε * r) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hrad
        dsimp [W]
        rw [← mul_assoc]
        exact le_mul_of_one_le_left' hcoef
      _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal 2 * W θ (1 + ε * r) := setLIntegral_le_lintegral _ _
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, affine_radial_mass he (hW θ),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  rw [cylinder, lintegral_prod _ (by unfold cis; fun_prop)]
  calc
    _ ≤ ∫⁻ θ in angleSet, ENNReal.ofReal (2 * ε⁻¹) * ∫⁻ t, W θ t := lintegral_mono bound
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, polar_mass hF]

private lemma translated_scaled_mass {ε : ℝ} (he : 0 < ε) (v : ℂ)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : ℂ, F ((z - v) / (ε : ℂ))) = ENNReal.ofReal (ε ^ 2) * ∫⁻ z : ℂ, F z := by
  rw [lintegral_sub_right_eq_self (fun z : ℂ => F (z / (ε : ℂ))) v]
  have hdiv (z : ℂ) : z / (ε : ℂ) = ε⁻¹ • z := by
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  simp_rw [hdiv]
  rw [← lintegral_map hF (measurable_const_smul (ε⁻¹ : ℝ)),
    map_addHaar_smul volume (inv_ne_zero he.ne'), Complex.finrank_real_complex,
    lintegral_smul_measure, smul_eq_mul, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg ε)]

/-- Every truncated output cylinder has finite measure (even when the interval is empty). -/
instance isFiniteMeasure_cylinder (R : ℝ) : IsFiniteMeasure (cylinder R) := by
  unfold cylinder angleSet
  infer_instance

private lemma curved_mass_le {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F (curvedSample ε x) ∂(cylinder R).prod (volume.restrict angleSet)) ≤
      ENNReal.ofReal (4 * π * ε) * ∫⁻ z : ℂ, F z := by
  have inner (a : ℝ) : (∫⁻ p, F (curvedSample ε (p, a)) ∂cylinder R) ≤
      ENNReal.ofReal (2 * ε) * ∫⁻ z, F z := by
    let G := fun z : ℂ => F ((z - cis a) / (ε : ℂ))
    have hG : Measurable G := by dsimp [G]; fun_prop
    calc
      _ ≤ ENNReal.ofReal (2 * ε⁻¹) * ∫⁻ z, G z := annulus_mass_le he hsmall hG
      _ = _ := by
        dsimp [G]
        rw [translated_scaled_mass he (cis a) hF, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ε⁻¹)]
        congr 2; field_simp
  rw [lintegral_prod_symm _ (by fun_prop)]
  calc
    _ ≤ ∫⁻ _ in angleSet, ENNReal.ofReal (2 * ε) * ∫⁻ z, F z := lintegral_mono inner
    _ = _ := by
      rw [setLIntegral_const, angle_mass, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring

/-! ## Change of variables for the flat sampling measure -/

/-- For fixed direction the full signed-offset/line-coordinate plane is just rotated
and reflected Cartesian coordinates. -/
theorem measurePreserving_flat_coordinates (θ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => cis θ * ((p.1 : ℂ) - Complex.I * (p.2 : ℂ)))
      volume volume := by
  have h := ((rotation (Circle.exp θ)).measurePreserving.comp Complex.conjLIE.measurePreserving).comp
    Complex.volume_preserving_equiv_real_prod.symm
  refine h.congr (by fun_prop) (Eventually.of_forall fun p => ?_)
  change cis θ * Complex.conjLIE (Complex.measurableEquivRealProd.symm p) = _
  congr 1
  apply Complex.ext <;> simp

private lemma flat_mass_le (R : ℝ) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F (flatSample x) ∂(cylinder R).prod volume) ≤ ENNReal.ofReal (2 * π) * ∫⁻ z, F z := by
  let G := fun (θ : ℝ) (p : ℝ × ℝ) => F (cis θ * ((p.1 : ℂ) - Complex.I * (p.2 : ℂ)))
  have hG (θ : ℝ) : Measurable (G θ) := by dsimp [G]; fun_prop
  have inner (θ : ℝ) : (∫⁻ r in Icc (-R) R, ∫⁻ s : ℝ, G θ (r, s)) ≤ ∫⁻ z, F z := by
    calc
      _ ≤ ∫⁻ r : ℝ, ∫⁻ s : ℝ, G θ (r, s) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ p : ℝ × ℝ, G θ p := (lintegral_prod _ (hG θ).aemeasurable).symm
      _ = _ := (measurePreserving_flat_coordinates θ).lintegral_comp hF
  have h' : Measurable (fun p : ℝ × ℝ => ∫⁻ s : ℝ, F (flatSample (p, s))) :=
    (hF.comp continuous_flatSample.measurable).lintegral_prod_right'
  rw [lintegral_prod _ (by fun_prop), cylinder, lintegral_prod _ h'.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in angleSet, ∫⁻ z, F z := lintegral_mono inner
    _ = _ := by rw [setLIntegral_const, angle_mass, mul_comm]

/-! ## Domination and absolute continuity of the joint sampling pushforwards -/

private lemma map_le_smul_of_tests {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → ℂ} (hT : Measurable T) {c : ℝ≥0∞}
    (h : ∀ F : ℂ → ℝ≥0∞, Measurable F → (∫⁻ x, F (T x) ∂μ) ≤ c * ∫⁻ z, F z) :
    μ.map T ≤ c • volume := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hm : Measurable (s.indicator (fun _ : ℂ => (1 : ℝ≥0∞))) := measurable_const.indicator hs
  have hh := h _ hm
  rw [← lintegral_map hm hT, lintegral_indicator_const hs, lintegral_indicator_const hs,
    one_mul, one_mul] at hh
  exact hh

/-- Unnormalized joint mass bound. `curved` itself includes a further factor `ε⁻¹`. -/
theorem curvedSample_map_le {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2) :
    ((cylinder R).prod (volume.restrict angleSet)).map (curvedSample ε) ≤
      ENNReal.ofReal (4 * π * ε) • (volume : Measure ℂ) :=
  map_le_smul_of_tests (continuous_curvedSample ε).measurable fun _ => curved_mass_le he hsmall

/-- The flat joint mass has density at most the length of the angle interval. -/
theorem flatSample_map_le (R : ℝ) :
    ((cylinder R).prod volume).map flatSample ≤ ENNReal.ofReal (2 * π) • (volume : Measure ℂ) :=
  map_le_smul_of_tests continuous_flatSample.measurable fun _ => flat_mass_le R

theorem quasiMeasurePreserving_curvedSample {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2) :
    QuasiMeasurePreserving (curvedSample ε) ((cylinder R).prod (volume.restrict angleSet)) volume :=
  ⟨(continuous_curvedSample ε).measurable, absolutelyContinuous_of_le_smul
    (curvedSample_map_le he hsmall)⟩

theorem quasiMeasurePreserving_flatSample (R : ℝ) :
    QuasiMeasurePreserving flatSample ((cylinder R).prod volume) volume :=
  ⟨continuous_flatSample.measurable, absolutelyContinuous_of_le_smul (flatSample_map_le R)⟩

/-! ## Operators on plane-a.e. representatives -/

theorem measurable_curved (ε : ℝ) {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable (curved ε f) := by
  have h := (hf.comp (continuous_curvedSample ε).measurable).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict angleSet)
  exact measurable_const.mul h.measurable

theorem measurable_flat {f : ℂ → ℝ} (hf : Measurable f) : Measurable (flat f) :=
  ((hf.comp continuous_flatSample.measurable).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem aestronglyMeasurable_curved {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {f : ℂ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (curved ε f) (cylinder R) :=
  ((hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_curvedSample he hsmall)).integral_prod_right').const_mul _

theorem aestronglyMeasurable_flat (R : ℝ) {f : ℂ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (flat f) (cylinder R) :=
  (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_flatSample R)).integral_prod_right'

/-- No measurability of the two chosen representatives is needed to transport an a.e. equality. -/
theorem curved_congr_ae {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) : curved ε f =ᵐ[cylinder R] curved ε g := by
  filter_upwards [ae_ae_of_ae_prod ((quasiMeasurePreserving_curvedSample he hsmall).ae_eq h)]
    with p hp
  exact congrArg (ε⁻¹ * ·) (integral_congr_ae hp)

theorem flat_congr_ae (R : ℝ) {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) :
    flat f =ᵐ[cylinder R] flat g := by
  filter_upwards [ae_ae_of_ae_prod ((quasiMeasurePreserving_flatSample R).ae_eq h)] with p hp
  exact integral_congr_ae hp

theorem integrable_curvedSample {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (f ∘ curvedSample ε) ((cylinder R).prod (volume.restrict angleSet)) :=
  ((hf.smul_measure ENNReal.ofReal_ne_top).mono_measure (curvedSample_map_le he hsmall)).comp_measurable
    (continuous_curvedSample ε).measurable

theorem integrable_flatSample (R : ℝ) {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (f ∘ flatSample) ((cylinder R).prod volume) :=
  ((hf.smul_measure ENNReal.ofReal_ne_top).mono_measure (flatSample_map_le R)).comp_measurable
    continuous_flatSample.measurable

/-- For an `L¹` input the inner integral of `curved` is genuine a.e. on the cylinder. -/
theorem curved_fiber_integrable_ae {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {f : ℂ → ℝ} (hf : Integrable f) : ∀ᵐ p ∂cylinder R,
    Integrable (fun a => f (curvedSample ε (p, a))) (volume.restrict angleSet) :=
  (integrable_curvedSample he hsmall hf).prod_right_ae

theorem flat_fiber_integrable_ae (R : ℝ) {f : ℂ → ℝ} (hf : Integrable f) :
    ∀ᵐ p ∂cylinder R, Integrable (fun s => f (flatSample (p, s))) :=
  (integrable_flatSample R hf).prod_right_ae

theorem integrable_curved {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {f : ℂ → ℝ} (hf : Integrable f) : Integrable (curved ε f) (cylinder R) :=
  (integrable_curvedSample he hsmall hf).integral_prod_left.const_mul _

theorem integrable_flat (R : ℝ) {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (flat f) (cylinder R) := (integrable_flatSample R hf).integral_prod_left

theorem curved_sub_ae {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    curved ε (f - g) =ᵐ[cylinder R] curved ε f - curved ε g := by
  filter_upwards [curved_fiber_integrable_ae he hsmall hf, curved_fiber_integrable_ae he hsmall hg]
    with p hp hq
  exact (congrArg (ε⁻¹ * ·) (integral_sub hp hq)).trans (mul_sub ..)

theorem flat_sub_ae (R : ℝ) {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    flat (f - g) =ᵐ[cylinder R] flat f - flat g := by
  filter_upwards [flat_fiber_integrable_ae R hf, flat_fiber_integrable_ae R hg] with p hp hq
  exact integral_sub hp hq

/-! ## Real `L¹` bounds, with the normalization of `RadonDefs` -/

private lemma integral_abs_comp_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → ℂ} (hT : Measurable T) {C : ℝ} (hC : 0 ≤ C)
    (hmap : μ.map T ≤ ENNReal.ofReal C • volume) {f : ℂ → ℝ} (hf : Integrable f) :
    (∫ x, |f (T x)| ∂μ) ≤ C * ∫ z, |f z| := by
  have hi := hf.abs.smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
  rw [← integral_map hT.aemeasurable (hi.mono_measure hmap).aestronglyMeasurable]
  calc
    _ ≤ ∫ z, |f z| ∂ENNReal.ofReal C • volume :=
      integral_mono_measure hmap (Eventually.of_forall fun z => abs_nonneg (f z)) hi
    _ = _ := by rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul]

private lemma integral_abs_fiber_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {F : α × β → ℝ}
    (hF : Integrable F (μ.prod ν)) :
    (∫ p, |∫ s, F (p, s) ∂ν| ∂μ) ≤ ∫ x, |F x| ∂μ.prod ν := by
  rw [integral_prod _ hF.abs]
  exact integral_mono hF.integral_prod_left.abs hF.abs.integral_prod_left
    fun _ => abs_integral_le_integral_abs

/-- Uniform `L¹(ℂ) → L¹(cylinder R)` bound for the normalized curved average. -/
theorem integral_abs_curved_le {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {f : ℂ → ℝ} (hf : Integrable f) :
    (∫ p, |curved ε f p| ∂cylinder R) ≤ (4 * π) * ∫ z : ℂ, |f z| := by
  have h := (integral_abs_fiber_le (integrable_curvedSample he hsmall hf)).trans
    (integral_abs_comp_le (continuous_curvedSample ε).measurable (by positivity)
      (curvedSample_map_le he hsmall) hf)
  simp only [curved, abs_mul, abs_of_pos (inv_pos.mpr he), integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr he.le)).trans_eq (by field_simp)

/-- Uniform `L¹(ℂ) → L¹(cylinder R)` bound for the flat line integral. -/
theorem integral_abs_flat_le (R : ℝ) {f : ℂ → ℝ} (hf : Integrable f) :
    (∫ p, |flat f p| ∂cylinder R) ≤ (2 * π) * ∫ z : ℂ, |f z| :=
  (integral_abs_fiber_le (integrable_flatSample R hf)).trans
    (integral_abs_comp_le continuous_flatSample.measurable (by positivity) (flatSample_map_le R) hf)

theorem integral_abs_curved_sub_le {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ p, |curved ε f p - curved ε g p| ∂cylinder R) ≤ (4 * π) * ∫ z : ℂ, |f z - g z| := by
  have h := integral_abs_curved_le he hsmall (hf.sub hg)
  exact (integral_congr_ae ((curved_sub_ae he hsmall hf hg).fun_comp abs)).symm.le.trans h

theorem integral_abs_flat_sub_le (R : ℝ) {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ p, |flat f p - flat g p| ∂cylinder R) ≤ (2 * π) * ∫ z : ℂ, |f z - g z| := by
  have h := integral_abs_flat_le R (hf.sub hg)
  exact (integral_congr_ae ((flat_sub_ae R hf hg).fun_comp abs)).symm.le.trans h

/-! ## Extension of strong convergence from continuous compactly supported inputs -/

private lemma integral_abs_sub_triangle {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v w : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) (hw : Integrable w μ) :
    (∫ x, |u x - w x| ∂μ) ≤ (∫ x, |u x - v x| ∂μ) + ∫ x, |v x - w x| ∂μ := by
  calc
    _ ≤ ∫ x, |u x - v x| + |v x - w x| ∂μ :=
      integral_mono (hu.sub hw).abs ((hu.sub hv).abs.add (hv.sub hw).abs) fun x => abs_sub_le ..
    _ = _ := integral_add (hu.sub hv).abs (hv.sub hw).abs

/-- Approximation error for a fixed input `f` in terms of the convergence error for `g`. -/
theorem integral_abs_curved_sub_flat_le {ε R : ℝ} (he : 0 < ε) (hsmall : ε * R ≤ 1 / 2)
    {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ p, |curved ε f p - flat f p| ∂cylinder R) ≤
      (6 * π) * (∫ z : ℂ, |f z - g z|) + ∫ p, |curved ε g p - flat g p| ∂cylinder R := by
  have hcf := integrable_curved he hsmall hf
  have hcg := integrable_curved he hsmall hg
  have hff := integrable_flat R hf
  have hfg := integrable_flat R hg
  have hc := integral_abs_curved_sub_le he hsmall hf hg
  have hd := integral_abs_flat_sub_le R hg hf
  simp_rw [abs_sub_comm (g _) (f _)] at hd
  linarith only [integral_abs_sub_triangle hcf hcg hff, integral_abs_sub_triangle hcg hfg hff,
    hc, hd]

/-- Density transfer along any positive scales tending to zero, including sequences or the
whole right-neighborhood filter. Only the test inputs are assumed continuous; the conclusion
is for the originally given representative of any plane `L¹` function. -/
theorem tendsto_integral_abs_curved_sub_flat_along_of_compact {ι : Type*} {l : Filter ι}
    {e : ι → ℝ} (R : ℝ) (he : Tendsto e l (𝓝[>] 0))
    (hcc : ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => ∫ p, |curved (e i) g p - flat g p| ∂cylinder R) l (𝓝 0))
    {f : ℂ → ℝ} (hf : Integrable f) :
    Tendsto (fun i => ∫ p, |curved (e i) f p - flat f p| ∂cylinder R) l (𝓝 0) := by
  obtain ⟨he0, hepos⟩ := tendsto_nhdsWithin_iff.mp he
  have hm : Tendsto (fun i => e i * R) l (𝓝 0) := by simpa using he0.mul_const R
  have hs := hm.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let η := δ / (12 * π)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨g, hgs, hdist, hgc, hg⟩ := hf.exists_hasCompactSupport_integral_sub_le hη
  simp only [Real.norm_eq_abs] at hdist
  have herr : (6 * π) * (∫ z : ℂ, |f z - g z|) ≤ δ / 2 := calc
    _ ≤ 6 * π * η := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = _ := by dsimp [η]; field_simp; ring
  have ht := (hcc g hgc hgs).eventually_lt_const (by positivity : 0 < δ / 2)
  filter_upwards [hepos, hs, ht] with i hi hsmall htest
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  exact (integral_abs_curved_sub_flat_le hi hsmall hf hg).trans_lt (by linarith)

/-- To prove fixed-input strong `L¹` convergence as `ε ↓ 0`, it suffices to prove it for
continuous compactly supported test inputs, on the same fixed cylinder. -/
theorem tendsto_integral_abs_curved_sub_flat_of_compact (R : ℝ)
    (hcc : ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun ε => ∫ p, |curved ε g p - flat g p| ∂cylinder R) (𝓝[>] 0) (𝓝 0))
    {f : ℂ → ℝ} (hf : Integrable f) :
    Tendsto (fun ε => ∫ p, |curved ε f p - flat f p| ∂cylinder R) (𝓝[>] 0) (𝓝 0) :=
  tendsto_integral_abs_curved_sub_flat_along_of_compact R tendsto_id hcc hf

end HNFixedRadon

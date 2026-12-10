import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Submission.HN12.PureGerm

/-!
# The planar law of the difference of two points on a circle

We use ordinary Lebesgue measure on an angular interval of length `2 * π`,
not probability measure on the circle. The radius map on each half of the
angular interval has a smooth inverse on the *open* interval `(0, 2 * R)`.
Using nonnegative integrals avoids any boundedness assumptions on the test.
-/

noncomputable section

namespace HN13TwoAngle

open MeasureTheory Set Real Function
open scoped ENNReal Real

/-- A full turn of unnormalized radian angles. -/
abbrev angleSet : Set ℝ := Ioc (-π) π

/-- The unit vector of angle `t`. -/
def cis (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[fun_prop] theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp [cis, add_mul, Complex.exp_add]

theorem cis_periodic : Periodic cis (2 * π) := by
  intro t
  simpa only [cis, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_mul_I_periodic (t : ℂ)

/-- Translating the angular variable preserves its full-turn integral for a periodic integrand. -/
theorem lintegral_angle_add {g : ℝ → ℝ≥0∞} (hg : Periodic g (2 * π)) (c : ℝ) :
    (∫⁻ t in angleSet, g (t + c)) = ∫⁻ t in angleSet, g t := by
  have : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * π)) ℝ volume :=
    ⟨fun a s _ ↦ measure_preimage_add _ _ _⟩
  calc
    _ = ∫⁻ t in Ioc (-π + c) (π + c), g t := by
      simpa only [angleSet, image_add_const_Ioc] using
        (measurePreserving_add_right volume c).setLIntegral_comp_emb
          (MeasurableEquiv.addRight c).measurableEmbedding g angleSet
    _ = _ := by
      have hT : 0 < 2 * π := by positivity
      have he := (isAddFundamentalDomain_Ioc hT (-π + c)).setLIntegral_eq
        (isAddFundamentalDomain_Ioc hT (-π)) g hg.map_vadd_zmultiples
      rwa [show -π + c + 2 * π = π + c by ring, show -π + 2 * π = π by ring] at he

/-- The phase of a complex coefficient is irrelevant to an angular integral. -/
theorem lintegral_mul_cis (f : ℂ → ℝ≥0∞) (z : ℂ) :
    (∫⁻ t in angleSet, f (z * cis t)) = ∫⁻ t in angleSet, f ((‖z‖ : ℂ) * cis t) := by
  calc
    _ = ∫⁻ t in angleSet, f ((‖z‖ : ℂ) * cis (t + z.arg)) := by
      refine lintegral_congr fun t ↦ ?_
      rw [cis_add, mul_comm (cis t), ← mul_assoc]
      rw [show (‖z‖ : ℂ) * cis z.arg = z from Complex.norm_mul_exp_arg_mul_I z]
    _ = _ := lintegral_angle_add (cis_periodic.comp (fun u ↦ f ((‖z‖ : ℂ) * u))) _

private theorem chord_norm {R : ℝ} (hR : 0 ≤ R) (h : ℝ) :
    ‖(R : ℂ) * (cis h - 1)‖ = 2 * R * |sin (h / 2)| := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, cis, mul_comm (h : ℂ),
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  ring

/-- Shear `a = h + b`, then rotate the `b` variable by a phase depending only on `h`. -/
theorem lintegral_twoAngle_chord {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b in angleSet, ∫⁻ a in angleSet, f ((R : ℂ) * (cis a - cis b))) =
    ∫⁻ h in angleSet, ∫⁻ t in angleSet, f (((2 * R * |sin (h / 2)| : ℝ) : ℂ) * cis t) := by
  calc
    _ = ∫⁻ b in angleSet, ∫⁻ h in angleSet, f (((R : ℂ) * (cis h - 1)) * cis b) := by
      refine lintegral_congr fun b ↦ ?_
      have he := lintegral_angle_add (cis_periodic.comp (fun u ↦ f ((R : ℂ) * (u - cis b)))) b
      change (∫⁻ h in angleSet, f ((R : ℂ) * (cis (h + b) - cis b))) =
        (∫⁻ t in angleSet, f ((R : ℂ) * (cis t - cis b))) at he
      rw [← he]
      refine lintegral_congr fun h ↦ ?_
      rw [cis_add]; congr 1; ring
    _ = ∫⁻ h in angleSet, ∫⁻ b in angleSet, f (((R : ℂ) * (cis h - 1)) * cis b) := by
      apply lintegral_lintegral_swap
      change AEMeasurable (fun p : ℝ × ℝ ↦ f (((R : ℂ) * (cis p.2 - 1)) * cis p.1)) _
      exact (hf.comp (Continuous.measurable (by fun_prop))).aemeasurable
    _ = _ := by
      refine lintegral_congr fun h ↦ ?_
      rw [lintegral_mul_cis, chord_norm hR]

/-- The density in the radius variable for one inverse branch of the chord. -/
def branchWeight (R r : ℝ) : ℝ := 1 / (R * √(1 - (r / (2 * R)) ^ 2))

private theorem lintegral_half_chord {R : ℝ} (hR : 0 < R) (g : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioo 0 π, g (2 * R * |sin (h / 2)|)) =
      ∫⁻ r in Ioo 0 (2 * R), ENNReal.ofReal (branchWeight R r) * g r := by
  let v (r : ℝ) := 2 * arcsin (r / (2 * R))
  have h2 : 0 < 2 * R := by positivity
  have hv : StrictMonoOn v (Icc 0 (2 * R)) := by
    intro x hx y hy hxy
    apply mul_lt_mul_of_pos_left _ zero_lt_two
    exact arcsin_lt_arcsin (by linarith [div_nonneg hx.1 h2.le])
      ((div_lt_div_iff_of_pos_right h2).2 hxy) ((div_le_one h2).mpr hy.2)
  have him : v '' Ioo 0 (2 * R) = Ioo 0 π := by
    have hc : Continuous v := by dsimp [v]; fun_prop
    rw [hc.continuousOn.image_Ioo_of_strictMonoOn h2.le hv]
    simp [v, h2.ne', arcsin_one, mul_div_cancel₀]
  have hd (r : ℝ) (hr : r ∈ Ioo 0 (2 * R)) :
      HasDerivWithinAt v (branchWeight R r) (Ioo 0 (2 * R)) r := by
    have h₀ : 0 < r / (2 * R) := div_pos hr.1 h2
    have h₁ : r / (2 * R) < 1 := (div_lt_one h2).mpr hr.2
    have hd' := ((hasDerivAt_arcsin (by linarith : r / (2 * R) ≠ -1) h₁.ne).comp r
      ((hasDerivAt_id' r).div_const (2 * R))).const_mul 2
    apply (hd'.congr_deriv ?_).hasDerivWithinAt
    simp [branchWeight, div_eq_mul_inv]; ring
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd
    (hv.mono Ioo_subset_Icc_self).injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have h₀ : 0 ≤ r / (2 * R) := div_nonneg hr.1.le h2.le
  have h₁ : r / (2 * R) ≤ 1 := (div_le_one h2).mpr hr.2.le
  have hpos : 0 ≤ branchWeight R r := by unfold branchWeight; positivity
  have hinv : 2 * R * |sin (v r / 2)| = r := by
    dsimp [v]
    rw [mul_div_cancel_left₀ _ two_ne_zero, sin_arcsin (by linarith) h₁, abs_of_nonneg h₀]
    field_simp
  rw [abs_of_nonneg hpos, hinv]

/-- Exact radial pushforward of one relative angle. The two inverse branches give a factor `2`. -/
theorem lintegral_chord_radius {R : ℝ} (hR : 0 < R) (g : ℝ → ℝ≥0∞) :
    (∫⁻ h in angleSet, g (2 * R * |sin (h / 2)|)) =
    ∫⁻ r in Ioo 0 (2 * R), ENNReal.ofReal (2 * branchWeight R r) * g r := by
  let G (h : ℝ) := g (2 * R * |sin (h / 2)|)
  have hsym : (∫⁻ h in Ioo (-π) 0, G h) = ∫⁻ h in Ioo 0 π, G h := by
    have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving
    have he := hneg.setLIntegral_comp_emb measurableEmbedding_neg G (Ioo 0 π)
    simpa only [image_neg_Ioo, neg_zero, G, neg_div, sin_neg, abs_neg] using he.symm
  change (∫⁻ h in Ioc (-π) π, G h) = _
  rw [← Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr pi_pos.le) pi_pos.le,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc, hsym, ← two_mul]
  change 2 * (∫⁻ h in Ioo 0 π, g (2 * R * |sin (h / 2)|)) = _
  rw [lintegral_half_chord hR, ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  simp only [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]

/-- The radial/angular version, before absorbing the polar Jacobian. -/
theorem lintegral_twoAngle_radial {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b in angleSet, ∫⁻ a in angleSet, f ((R : ℂ) * (cis a - cis b))) =
    ∫⁻ r in Ioo 0 (2 * R), ENNReal.ofReal (2 * branchWeight R r) *
      (∫⁻ t in angleSet, f ((r : ℂ) * cis t)) := by
  rw [lintegral_twoAngle_chord hR.le hf]
  exact lintegral_chord_radius hR (fun r ↦ ∫⁻ t in angleSet, f ((r : ℂ) * cis t))

private theorem polar_symm (p : ℝ × ℝ) : Complex.polarCoord.symm p = (p.1 : ℂ) * cis p.2 := by
  simp [cis, Complex.exp_mul_I]

/-- The ball version of complex polar coordinates, in the same angular convention as `cis`. -/
theorem lintegral_ball_polar (s : ℝ) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in Metric.ball 0 s, F z) =
      ∫⁻ r in Ioo 0 s, ∫⁻ t in angleSet, ENNReal.ofReal r * F ((r : ℂ) * cis t) := by
  let B := Metric.ball (0 : ℂ) s
  let D := Ioo 0 s ×ˢ Ioo (-π) π
  let H (p : ℝ × ℝ) := ENNReal.ofReal p.1 * F ((p.1 : ℂ) * cis p.2)
  have hD : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hH : Measurable H := by dsimp [H]; fun_prop
  have hsub : D ⊆ polarCoord.target := fun p hp ↦ ⟨hp.1.1, hp.2⟩
  calc
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * B.indicator F (Complex.polarCoord.symm p) := by
      exact (lintegral_indicator hB F).symm.trans
        (Complex.lintegral_comp_polarCoord_symm (B.indicator F)).symm
    _ = ∫⁻ p in polarCoord.target, D.indicator H p := by
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
      have hp' : p.1 ∈ Ioi 0 ∧ p.2 ∈ Ioo (-π) π := hp
      have him : Complex.polarCoord.symm p ∈ B ↔ p.1 < s := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp'.1]
      by_cases h : p.1 < s
      · rw [indicator_of_mem (him.mpr h), indicator_of_mem (show p ∈ D from ⟨⟨hp'.1, h⟩, hp'.2⟩)]
        simp only [H, polar_symm]
      · have hnot : p ∉ D := fun hpD ↦ h hpD.1.2
        rw [indicator_of_notMem (mt him.mp h), indicator_of_notMem hnot, mul_zero]
    _ = ∫⁻ p in D, H p := by
      rw [lintegral_indicator hD, Measure.restrict_restrict hD, inter_eq_left.mpr hsub]
    _ = _ := by
      rw [Measure.volume_eq_prod, setLIntegral_prod H hH.aemeasurable]
      simp only [H, restrict_Ioo_eq_restrict_Ioc (a := -π), angleSet]

/-- The density with respect to planar Lebesgue measure (unnormalized angles).
We only integrate this function on the open disk of radius `2 * R`; its value at zero
is immaterial. -/
def density (R : ℝ) (z : ℂ) : ℝ := 2 / (R * ‖z‖ * √(1 - (‖z‖ / (2 * R)) ^ 2))

@[fun_prop] theorem measurable_density (R : ℝ) : Measurable (density R) := by
  unfold density; fun_prop

/-- For any positive radius and any nonnegative Borel test, the law of the circle difference
has the explicit `density R` on the disk. No compact support or integrability is required. -/
theorem lintegral_twoAngle {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b in angleSet, ∫⁻ a in angleSet, f ((R : ℂ) * (cis a - cis b))) =
      ∫⁻ z in Metric.ball 0 (2 * R), ENNReal.ofReal (density R z) * f z := by
  rw [lintegral_twoAngle_radial hR hf, lintegral_ball_polar (2 * R)
    (F := fun z ↦ ENNReal.ofReal (density R z) * f z) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr.1.le]
  congr 2
  have hn : ‖(r : ℂ) * cis t‖ = r := by simp [cis, Real.norm_of_nonneg hr.1.le]
  simp only [density, branchWeight, hn]
  have h2 : 0 < 2 * R := by positivity
  have h₀ : 0 < r / (2 * R) := div_pos hr.1 h2
  have h₁ : r / (2 * R) < 1 := (div_lt_one h2).mpr hr.2
  have hs : 0 < √(1 - (r / (2 * R)) ^ 2) := sqrt_pos.2 (by
    nlinarith [mul_pos (sub_pos.mpr h₁) (by linarith : 0 < 1 + r / (2 * R))])
  field_simp [hr.1.ne', hR.ne', hs.ne']

/-- Unnormalized radian measure of a full turn. -/
abbrev angleMeasure : Measure ℝ := volume.restrict angleSet

/-- The ordered angle pair is `(a, b)`, giving the oriented chord from `b` to `a`. -/
def chord (R : ℝ) (p : ℝ × ℝ) : ℂ := (R : ℂ) * (cis p.1 - cis p.2)

@[fun_prop] theorem continuous_chord (R : ℝ) : Continuous (chord R) := by unfold chord; fun_prop

/-- Pushforward form of the two-angle formula. -/
theorem map_chord {R : ℝ} (hR : 0 < R) :
    (angleMeasure.prod angleMeasure).map (chord R) =
      (volume.restrict (Metric.ball 0 (2 * R))).withDensity (fun z ↦ ENNReal.ofReal (density R z)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (continuous_chord R).measurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_density R).ennreal_ofReal hf]
  exact (lintegral_prod_symm (f ∘ chord R) (hf.comp (continuous_chord R).measurable).aemeasurable).trans
    (lintegral_twoAngle hR hf)

/-- In particular, a planar null set pulls back to a null set of angle pairs. -/
theorem map_chord_absolutelyContinuous {R : ℝ} (hR : 0 < R) :
    (angleMeasure.prod angleMeasure).map (chord R) ≪ volume := by
  rw [map_chord hR]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

theorem density_nonneg {R : ℝ} (hR : 0 ≤ R) (z : ℂ) : 0 ≤ density R z := by
  unfold density; positivity

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bochner version for a planar a.e. strongly measurable test whose pullback is integrable. -/
theorem integral_twoAngle_of_integrable {R : ℝ} (hR : 0 < R) {f : ℂ → E}
    (hf : AEStronglyMeasurable f volume) (hi : Integrable (f ∘ chord R) (angleMeasure.prod angleMeasure)) :
    (∫ b in angleSet, ∫ a in angleSet, f ((R : ℂ) * (cis a - cis b))) =
      ∫ z in Metric.ball 0 (2 * R), density R z • f z := by
  have hm := hf.mono_ac (map_chord_absolutelyContinuous hR)
  calc
    _ = ∫ p, f (chord R p) ∂angleMeasure.prod angleMeasure := (integral_prod_symm _ hi).symm
    _ = ∫ z, f z ∂(angleMeasure.prod angleMeasure).map (chord R) :=
      (integral_map (continuous_chord R).measurable.aemeasurable hm).symm
    _ = _ := by
      rw [map_chord hR, integral_withDensity_eq_integral_toReal_smul
        (measurable_density R).ennreal_ofReal (by simp) f]
      simp only [ENNReal.toReal_ofReal (density_nonneg hR.le _)]

/-- Integrability can be checked equivalently on either side of the formula. -/
theorem integrable_comp_chord_iff {R : ℝ} (hR : 0 < R) {f : ℂ → E}
    (hf : AEStronglyMeasurable f volume) :
    Integrable (f ∘ chord R) (angleMeasure.prod angleMeasure) ↔
    IntegrableOn (fun z ↦ density R z • f z) (Metric.ball 0 (2 * R)) := by
  rw [← integrable_map_measure (hf.mono_ac (map_chord_absolutelyContinuous hR))
    (continuous_chord R).measurable.aemeasurable, map_chord hR,
    integrable_withDensity_iff_integrable_smul' (measurable_density R).ennreal_ofReal (by simp)]
  simp only [IntegrableOn, ENNReal.toReal_ofReal (density_nonneg hR.le _)]

omit [NormedSpace ℝ E] in
/-- A continuous test is integrable on the angle square after taking the chord. -/
theorem integrable_comp_chord (R : ℝ) {f : ℂ → E} (hf : Continuous f) :
    Integrable (f ∘ chord R) (angleMeasure.prod angleMeasure) := by
  rw [angleMeasure, Measure.prod_restrict]
  have hi : IntegrableOn (f ∘ chord R) (Icc (-π) π ×ˢ Icc (-π) π) (volume.prod volume) :=
    (hf.comp (continuous_chord R)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- For a continuous (possibly signed or vector-valued) test, integrability of its angle
pullback is automatic on the bounded angle square. This includes tests supported in `‖z‖ ≤ 3`. -/
theorem integral_twoAngle {R : ℝ} (hR : 0 < R) {f : ℂ → E} (hf : Continuous f) :
    (∫ b in angleSet, ∫ a in angleSet, f ((R : ℂ) * (cis a - cis b))) =
      ∫ z in Metric.ball 0 (2 * R), density R z • f z :=
  integral_twoAngle_of_integrable hR hf.aestronglyMeasurable (integrable_comp_chord R hf)

end Bochner

/-- The total mass is the area of the original radian parameter square. -/
theorem integral_density {R : ℝ} (hR : 0 < R) :
    (∫ z in Metric.ball 0 (2 * R), density R z) = (2 * π) ^ 2 := by
  have ha : volume.real angleSet = 2 * π := by
    rw [angleSet, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [pi_pos])]
    ring
  simpa only [setIntegral_const, ha, smul_eq_mul, mul_one, sq] using
    (integral_twoAngle hR (f := fun _ : ℂ ↦ (1 : ℝ)) continuous_const).symm

/-- Uniform local approximation by the limiting `2 / ‖z‖` kernel. In particular, on
`‖z‖ ≤ 3` and for `R ≥ 3`, the error is at most `3 / R²`. At `z = 0` both totalized
expressions vanish. -/
theorem abs_scaled_density_sub_le {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    |R * density R z - 2 / ‖z‖| ≤ ‖z‖ / R ^ 2 := by
  by_cases hz0 : ‖z‖ = 0
  · simp [density, hz0]
  let r := ‖z‖
  let x := r / (2 * R)
  let s := √(1 - x ^ 2)
  have hr : 0 < r := (norm_nonneg z).lt_of_ne' hz0
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 / 2 := (div_le_iff₀ (by positivity : 0 < 2 * R)).2 (by linarith)
  have hx2 := pow_le_pow_left₀ hx hx' 2
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - x ^ 2 := sq_sqrt (by linarith)
  have hs' : 1 / 2 ≤ s := by
    by_contra! h
    linarith [pow_le_pow_left₀ hs0 h.le 2]
  have hs : 0 < s := by linarith
  have hsp : 0 < 1 + s := by positivity
  have he : 1 - s = x ^ 2 / (1 + s) := (eq_div_iff hsp.ne').2 (by nlinarith)
  change |R * (2 / (R * r * s)) - 2 / r| ≤ r / R ^ 2
  calc
    _ = |2 / r * ((1 - s) / s)| := by congr 1; field_simp
    _ = |r / R ^ 2 / (2 * s * (1 + s))| := by
      rw [he, show x ^ 2 = r ^ 2 / (2 * R) ^ 2 from div_pow ..]
      congr 1; field_simp
    _ ≤ _ := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      apply le_mul_of_one_le_right (by positivity)
      calc
        (1 : ℝ) ≤ 2 * s := by linarith
        _ ≤ 2 * s * (1 + s) := le_mul_of_one_le_right (by positivity) (by linarith)

end HN13TwoAngle

import Submission.P6Aux.CircleKernel
import Submission.HN13Physical

/-!
# Polar pullback on a fixed cylinder

The parameter pair is `(θ, s)`, with unnormalized radian measure in `θ`.
For `ε > 0` and `ε * L ≤ 1/2`, the polar Jacobian `ε * (1 + ε * s)`
is at least `ε / 2` throughout the cylinder. We first prove the comparison
for nonnegative integrals, so no pullback integrability is assumed.
-/

noncomputable section
namespace HNPolarBound
open MeasureTheory Set HNCircleKernel
open scoped ENNReal Real

/-- Angular measure first, Lebesgue measure on `[-L,L]` second. -/
abbrev cylinder (L : ℝ) : Measure (ℝ × ℝ) := m.prod (volume.restrict (Icc (-L) L))

/-- The point at angle `p.1` and radius `1 + ε * p.2`. -/
def q (ε : ℝ) (p : ℝ × ℝ) : ℂ := ((1 + ε * p.2 : ℝ) : ℂ) * cis p.1

@[fun_prop] theorem measurable_q (ε : ℝ) : Measurable (q ε) := by unfold q; fun_prop

/-- The pullback of any nonnegative Borel test is controlled by `2 / ε`
times its planar integral, even if that integral is infinite. -/
theorem lintegral_comp_q_le {ε L : ℝ} (hε : 0 < ε) (hεL : ε * L ≤ 1 / 2)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (q ε p) ∂cylinder L) ≤ ENNReal.ofReal (2 / ε) * ∫⁻ z, F z := by
  let R (s : ℝ) := 1 + ε * s
  let G (r : ℝ) := ∫⁻ θ, F ((r : ℂ) * cis θ) ∂m
  let J (r : ℝ) := ENNReal.ofReal r * G r
  have hR (s : ℝ) (hs : s ∈ Icc (-L) L) : 1 / 2 ≤ R s ∧ R s < 2 := by
    dsimp [R]
    have hlo := mul_le_mul_of_nonneg_left hs.1 hε.le
    have hhi := mul_le_mul_of_nonneg_left hs.2 hε.le
    rw [mul_neg] at hlo
    constructor <;> linarith
  have hd (s : ℝ) (_ : s ∈ Icc (-L) L) : HasDerivWithinAt R ε (Icc (-L) L) s := by
    simpa [R] using (((hasDerivAt_id' s).const_mul ε).const_add 1).hasDerivWithinAt
  have hinj : InjOn R (Icc (-L) L) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hε.ne' (add_left_cancel h)
  have hsub : R '' Icc (-L) L ⊆ Ioo 0 2 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨lt_of_lt_of_le (by norm_num) (hR s hs).1, (hR s hs).2⟩
  have hpolar : (∫⁻ r in Ioo 0 2, J r) = ∫⁻ z in Metric.ball 0 2, F z := by
    simpa only [J, G, m, HN13TwoAngle.angleSet, cis, HN13TwoAngle.cis,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using
      (HN13TwoAngle.lintegral_ball_polar 2 hF).symm
  calc
    _ = ∫⁻ s in Icc (-L) L, G (R s) := lintegral_prod_symm' _ (hF.comp (measurable_q ε))
    _ ≤ ∫⁻ s in Icc (-L) L, ENNReal.ofReal (2 / ε) * (ENNReal.ofReal ε * J (R s)) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      have hscale : ENNReal.ofReal 1 ≤ ENNReal.ofReal (2 / ε) *
          (ENNReal.ofReal ε * ENNReal.ofReal (R s)) := by
        rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_assoc, div_mul_cancel₀ _ hε.ne']
        linarith [(hR s hs).1]
      simpa only [J, ENNReal.ofReal_one, one_mul, mul_assoc] using
        mul_le_mul_left hscale (G (R s))
    _ = ENNReal.ofReal (2 / ε) * ∫⁻ r in R '' Icc (-L) L, J r := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hd hinj, abs_of_pos hε]
    _ ≤ ENNReal.ofReal (2 / ε) * ∫⁻ r in Ioo 0 2, J r := by
      exact mul_le_mul_right (lintegral_mono_set hsub) _
    _ ≤ _ := by
      rw [hpolar]
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- Square integrability on the plane implies square integrability on the cylinder. -/
theorem integrable_sq_comp_q {ε L : ℝ} (hε : 0 < ε) (hεL : ε * L ≤ 1 / 2)
    {g : ℂ → ℝ} (hg : Measurable g) (hi : Integrable (fun z ↦ (g z)^2)) :
    Integrable (fun p ↦ (g (q ε p))^2) (cylinder L) := by
  have hb := lintegral_comp_q_le hε hεL (F := fun z ↦ ENNReal.ofReal ((g z)^2)) (by fun_prop)
  refine ⟨(by fun_prop : Measurable (fun p ↦ (g (q ε p))^2)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).2 (hb.trans_lt ?_)⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).1 hi.hasFiniteIntegral)

/-- The squared `L²` estimate, stated for Bochner integrals of actual functions. -/
theorem integral_sq_comp_q_le {ε L : ℝ} (hε : 0 < ε) (hεL : ε * L ≤ 1 / 2)
    {g : ℂ → ℝ} (hg : Measurable g) (hi : Integrable (fun z ↦ (g z)^2)) :
    (∫ p, (g (q ε p))^2 ∂cylinder L) ≤ 2 * (∫ z, (g z)^2) / ε := by
  have hb := lintegral_comp_q_le hε hεL (F := fun z ↦ ENNReal.ofReal ((g z)^2)) (by fun_prop)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_comp_q hε hεL hg hi)
    (.of_forall fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at hb
  have hnn : 0 ≤ (2 / ε) * ∫ z, (g z)^2 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ((ENNReal.ofReal_le_ofReal_iff hnn).mp hb).trans_eq (by ring)

/-- The (unnormalized) total mass of the output cylinder. -/
theorem cylinder_real_univ {L : ℝ} (hL : 0 ≤ L) : (cylinder L).real univ = 4 * π * L := by
  rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod, m,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ π - -π),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ L - -L)]
  ring

private theorem memLp_two_comp_q {ε L : ℝ} (hε : 0 < ε) (hεL : ε * L ≤ 1 / 2)
    {g : ℂ → ℝ} (hg : Measurable g) (hi : Integrable (fun z ↦ (g z)^2)) :
    MemLp (fun p ↦ g (q ε p)) 2 (cylinder L) :=
  (memLp_two_iff_integrable_sq (hg.comp (measurable_q ε)).aestronglyMeasurable).2
    (integrable_sq_comp_q hε hεL hg hi)

/-- The pullback itself is integrable on the finite cylinder. -/
theorem integrable_comp_q {ε L : ℝ} (hε : 0 < ε) (hεL : ε * L ≤ 1 / 2)
    {g : ℂ → ℝ} (hg : Measurable g) (hi : Integrable (fun z ↦ (g z)^2)) :
    Integrable (fun p ↦ g (q ε p)) (cylinder L) :=
  (memLp_two_comp_q hε hεL hg hi).integrable (by norm_num)

/-- Fixed-cylinder `L¹` bound by planar squared error divided by `ε`.
The constant `√(8 * π * L)` includes the full unnormalized cylinder mass. -/
theorem integral_abs_comp_q_le {ε L : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (hεL : ε * L ≤ 1 / 2)
    {g : ℂ → ℝ} (hg : Measurable g) (hi : Integrable (fun z ↦ (g z)^2)) :
    (∫ p, |g (q ε p)| ∂cylinder L) ≤ √(8 * π * L) * √((∫ z, (g z)^2) / ε) := by
  calc
    _ ≤ √(4 * π * L) * √(∫ p, (g (q ε p))^2 ∂cylinder L) := by
      simpa [Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, cylinder_real_univ hL] using
        integral_mul_norm_le_Lp_mul_Lq (μ := cylinder L) (f := fun _ ↦ (1 : ℝ))
          (g := fun p ↦ g (q ε p)) Real.HolderConjugate.two_two (memLp_const _)
          (by simpa only [ENNReal.ofReal_ofNat] using memLp_two_comp_q hε hεL hg hi)
    _ ≤ √(4 * π * L) * √(2 * (∫ z, (g z)^2) / ε) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (integral_sq_comp_q_le hε hεL hg hi))
        (Real.sqrt_nonneg _)
    _ = _ := by
      rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc,
        ← Real.sqrt_mul (by positivity : 0 ≤ 4 * π * L), show 4 * π * L * 2 = 8 * π * L by ring]

end HNPolarBound

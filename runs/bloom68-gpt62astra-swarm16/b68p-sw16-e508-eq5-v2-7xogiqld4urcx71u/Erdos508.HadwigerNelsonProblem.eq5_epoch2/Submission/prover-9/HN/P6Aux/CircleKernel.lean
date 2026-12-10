import Mathlib
import Submission.HN.HN13TwoAngle

/-! The pushforward of two copies of unnormalized radian measure under chord difference. -/
noncomputable section
namespace HNCircleKernel
open Set MeasureTheory
open scoped ENNReal

/-- Radian measure of total mass `2 * π` (not a probability). -/
def m : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)

instance : IsFiniteMeasure m := by unfold m; infer_instance

/-- The point at radian angle `t` on the unit circle. -/
def cis (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

/-- Planar density of the difference of two independent points, for unnormalized angular
measure. The values at `0` and at radius `2` are chosen to be zero. -/
def κ (z : ℂ) : ℝ :=
  if 0 < ‖z‖ ∧ ‖z‖ < 2 then 4 / (‖z‖ * Real.sqrt (4 - ‖z‖ ^ 2)) else 0

@[fun_prop] theorem measurable_cis : Measurable cis := by unfold cis; fun_prop

@[fun_prop] theorem measurable_κ : Measurable κ := by
  unfold κ
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)) (by fun_prop) measurable_const

theorem κ_nonneg (z : ℂ) : 0 ≤ κ z := by
  unfold κ
  split_ifs <;> positivity

/-- Bridge between the polar-coordinate normalization and the totalized density `κ`.
The two real densities agree *pointwise* after extending the first by zero. -/
private theorem ball_withDensity_eq :
    (volume.restrict (Metric.ball (0 : ℂ) 2)).withDensity
      (fun z ↦ ENNReal.ofReal (2 / (‖z‖ * Real.sqrt (1 - (‖z‖ / 2)^2)) : ℝ)) =
    volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (κ z)) := by
  rw [← withDensity_indicator measurableSet_ball]
  congr 1
  funext z
  by_cases h : ‖z‖ < 2
  · rw [Set.indicator_of_mem (mem_ball_zero_iff.mpr h)]
    by_cases hz : z = 0
    · simp [hz, κ]
    rw [κ, if_pos ⟨norm_pos_iff.mpr hz, h⟩]
    apply congrArg ENNReal.ofReal
    rw [show 1 - (‖z‖ / 2)^2 = (4 - ‖z‖^2) / 4 by ring,
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num; ring
  · rw [Set.indicator_of_notMem (fun hz ↦ h (mem_ball_zero_iff.mp hz))]
    simp [κ, h]

/-- Exact planar law of the oriented chord, for two independent copies of radian measure. -/
theorem map_cis_sub :
    Measure.map (fun st : ℝ × ℝ ↦ cis st.1 - cis st.2) (m.prod m) =
      volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (κ z)) := by
  rw [← ball_withDensity_eq]
  have hc : HN13TwoAngle.chord 1 = fun st : ℝ × ℝ ↦ cis st.1 - cis st.2 := by
    funext st
    simp [HN13TwoAngle.chord, HN13TwoAngle.cis, cis]
  have hm : HN13TwoAngle.angleMeasure = m := rfl
  simpa only [hc, hm, HN13TwoAngle.density, one_mul, mul_one]
    using HN13TwoAngle.map_chord (R := 1) zero_lt_one

theorem lintegral_cis_sub {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ st : ℝ × ℝ, f (cis st.1 - cis st.2) ∂m.prod m) =
      ∫⁻ z : ℂ, ENNReal.ofReal (κ z) * f z := by
  calc
    _ = ∫⁻ z : ℂ, f z ∂(m.prod m).map (fun st ↦ cis st.1 - cis st.2) :=
      (lintegral_map hf (by fun_prop)).symm
    _ = _ := by
      rw [map_cis_sub, lintegral_withDensity_eq_lintegral_mul _ measurable_κ.ennreal_ofReal hf]
      rfl

theorem integral_cis_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : AEStronglyMeasurable f volume) :
    (∫ st : ℝ × ℝ, f (cis st.1 - cis st.2) ∂m.prod m) = ∫ z : ℂ, κ z • f z := by
  have hac : (m.prod m).map (fun st ↦ cis st.1 - cis st.2) ≪ volume := by
    rw [map_cis_sub]
    exact withDensity_absolutelyContinuous _ _
  calc
    _ = ∫ z : ℂ, f z ∂(m.prod m).map (fun st ↦ cis st.1 - cis st.2) :=
      (integral_map (by fun_prop) (hf.mono_ac hac)).symm
    _ = _ := by
      rw [map_cis_sub, integral_withDensity_eq_integral_toReal_smul measurable_κ.ennreal_ofReal (by simp) f]
      simp only [ENNReal.toReal_ofReal (κ_nonneg _)]

theorem lintegral_κ : ∫⁻ z : ℂ, ENNReal.ofReal (κ z) = ENNReal.ofReal ((2 * Real.pi)^2) := by
  calc
    _ = (volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (κ z))) univ := by simp
    _ = _ := by
      rw [← map_cis_sub, Measure.map_apply (by fun_prop) MeasurableSet.univ]
      rw [preimage_univ, ← univ_prod_univ, Measure.prod_prod]
      simp [m, sub_neg_eq_add, pow_two, ENNReal.ofReal_mul, two_mul, Real.pi_pos.le]

theorem integral_κ : ∫ z : ℂ, κ z = (2 * Real.pi)^2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall κ_nonneg) measurable_κ.aestronglyMeasurable,
    lintegral_κ, ENNReal.toReal_ofReal (sq_nonneg _)]

theorem integrable_κ : Integrable κ := by
  refine ⟨measurable_κ.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall κ_nonneg)).2 ?_⟩
  rw [lintegral_κ]
  exact ENNReal.ofReal_lt_top

end HNCircleKernel

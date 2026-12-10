import Submission.HN.R16ExactMask

/-! `Ioc (-π) π` real-radian windows and the multiplicative unit circle with its
Haar probability.  All a.e. transfers, in either direction, preserve arbitrary
(non-Borel) predicates.  The angle/sum sampling can therefore keep the original
representative of a plane coloring. -/
noncomputable section
namespace R16Radian
open MeasureTheory Measure Set Filter Function
open scoped Topology ENNReal Real

abbrev window := Ioc (-Real.pi) Real.pi
abbrev m : Measure ℝ := volume.restrict window
abbrev τ : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi)
abbrev arg (u : Circle) : ℝ := (u:ℂ).arg
abbrev R : Circle := R16Mask.R

variable [MeasurableSpace Circle] [BorelSpace Circle]
variable (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

lemma arg_meas : Measurable arg := Complex.measurable_arg.comp (by fun_prop)

omit [MeasurableSpace Circle] [BorelSpace Circle] in
private lemma posτ : (τ:ℝ≥0∞) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

/-- Inverse to `R16Mask.exp_mp` on the actual radian window. -/
theorem arg_mp : MeasurePreserving arg (τ • μ) m := by
  refine ⟨arg_meas, ?_⟩
  rw [← (R16Mask.exp_mp μ).map_eq, Measure.map_map arg_meas Circle.exp.continuous.measurable]
  apply (Measure.map_congr (g := id) _).trans Measure.map_id
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := -Real.pi) (b := Real.pi))] with t ht
  exact Circle.arg_exp ht.1 ht.2

/-- In particular inverse angle pullbacks do not alter nullness. -/
theorem arg_qmp : QuasiMeasurePreserving arg μ m :=
  (arg_mp μ).quasiMeasurePreserving.mono_left (absolutelyContinuous_smul posτ)

theorem exp_qmp : QuasiMeasurePreserving Circle.exp m μ :=
  (R16Mask.exp_mp μ).quasiMeasurePreserving.mono_right smul_absolutelyContinuous

theorem arg_normalized_mp : MeasurePreserving arg μ (τ⁻¹ • m) := by
  simpa only [smul_smul, ENNReal.inv_mul_cancel posτ ENNReal.ofReal_ne_top, one_smul] using
    (arg_mp μ).smul_measure τ⁻¹

theorem exp_normalized_mp : MeasurePreserving Circle.exp (τ⁻¹ • m) μ := by
  simpa only [smul_smul, ENNReal.inv_mul_cancel posτ ENNReal.ofReal_ne_top, one_smul] using
    (R16Mask.exp_mp μ).smul_measure τ⁻¹

/-- The statement under `∀ᵐ` need not be measurable. -/
theorem ae_exp_iff {P : Circle → Prop} : (∀ᵐ u ∂μ, P u) ↔ ∀ᵐ a ∂m, P (Circle.exp a) := by
  constructor
  · intro h; exact (exp_qmp μ).tendsto_ae h
  intro h
  have h' : ∀ᵐ u ∂μ, P (Circle.exp (arg u)) := (arg_qmp μ).tendsto_ae h
  simpa only [arg, Circle.exp_arg] using h'

theorem ae_arg_iff {P : ℝ → Prop} : (∀ᵐ a ∂m, P a) ↔ ∀ᵐ u ∂μ, P (arg u) := by
  refine ⟨fun h ↦ (arg_qmp μ).tendsto_ae h, fun h ↦ ?_⟩
  filter_upwards [(exp_qmp μ).tendsto_ae h, ae_restrict_mem measurableSet_Ioc] with t ht hw
  change P (arg (Circle.exp t)) at ht
  rwa [show arg (Circle.exp t) = t from Circle.arg_exp hw.1 hw.2] at ht

theorem ae_pair_exp_iff {P : Circle × Circle → Prop} : (∀ᵐ p ∂μ.prod μ, P p) ↔
    ∀ᵐ p ∂m.prod m, P (Prod.map Circle.exp Circle.exp p) := by
  constructor
  · intro h; exact (MeasureTheory.QuasiMeasurePreserving.prodMap (exp_qmp μ) (exp_qmp μ)).tendsto_ae h
  intro h
  have h' : ∀ᵐ p ∂μ.prod μ, P (Prod.map Circle.exp Circle.exp (Prod.map arg arg p)) :=
    (MeasureTheory.QuasiMeasurePreserving.prodMap (arg_qmp μ) (arg_qmp μ)).tendsto_ae h
  simpa [Prod.map_def, arg, Circle.exp_arg] using h'

theorem ae_pair_arg_iff {P : ℝ × ℝ → Prop} : (∀ᵐ p ∂m.prod m, P p) ↔
    ∀ᵐ p ∂μ.prod μ, P (Prod.map arg arg p) := by
  refine ⟨fun h ↦ (MeasureTheory.QuasiMeasurePreserving.prodMap (arg_qmp μ) (arg_qmp μ)).tendsto_ae h, fun h ↦ ?_⟩
  have h' : ∀ᵐ p ∂m.prod m, P (Prod.map arg arg (Prod.map Circle.exp Circle.exp p)) :=
    (MeasureTheory.QuasiMeasurePreserving.prodMap (exp_qmp μ) (exp_qmp μ)).tendsto_ae h
  have hwin : ∀ᵐ t ∂m, arg (Circle.exp t) = t :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ ht ↦ Circle.arg_exp ht.1 ht.2)
  filter_upwards [h', quasiMeasurePreserving_fst.tendsto_ae hwin,
    quasiMeasurePreserving_snd.tendsto_ae hwin] with p hp h1 h2
  change arg (Circle.exp p.1) = p.1 at h1
  change arg (Circle.exp p.2) = p.2 at h2
  simpa only [Prod.map, h1, h2, Prod.mk.eta] using hp

omit [MeasurableSpace Circle] [BorelSpace Circle] in
/-- Pointwise, even across the branch cut. -/
theorem periodic_arg_exp {Y : Type*} {f : ℝ → Y} (hf : Periodic f (2*Real.pi)) (a : ℝ) :
    f (arg (Circle.exp a)) = f a := by
  rw [arg, Circle.coe_exp, Complex.arg_exp_mul_I]
  simpa only [toIocMod] using hf.sub_zsmul_eq (x := a) (toIocDiv Real.two_pi_pos (-Real.pi) a)

omit [MeasurableSpace Circle] [BorelSpace Circle] in
theorem periodic_arg_turn {Y : Type*} {f : ℝ → Y} (hf : Periodic f (2*Real.pi)) (u : Circle) :
    f (arg (R*u)) = f (arg u + Real.pi/3) := by
  rw [show R * u = Circle.exp (arg u + Real.pi/3) by
    rw [add_comm, Circle.exp_add, arg, Circle.exp_arg]; rfl]
  exact periodic_arg_exp hf _

theorem measure_arg_preimage {S : Set ℝ} (hS : NullMeasurableSet S m) :
    μ (arg ⁻¹' S) = τ⁻¹ * m S := by
  exact (arg_normalized_mp μ).measure_preimage (hS.mono_ac smul_absolutelyContinuous)

end R16Radian

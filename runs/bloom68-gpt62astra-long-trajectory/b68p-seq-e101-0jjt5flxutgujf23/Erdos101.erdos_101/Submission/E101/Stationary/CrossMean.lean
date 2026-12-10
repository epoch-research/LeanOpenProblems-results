import Submission.E101.Stationary.CrossTiling
import Submission.E101.Stationary.CrossRect
import Submission.E101.Stationary.CrossMoment

/-! # The whole-wire crossing intensity in the unit half-open lattice square

This is a **measure identity on marks**. Only the macroscopic position law
has a Lebesgue factor. The proof of the first moment never takes an expectation
of a product of two strip masses.
-/

namespace E101.Stationary
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {v : A → ℝ} {w : B → ℝ} {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)} {μ : Measure Ω}

/-- Expected crossing mark measure in `[0,1) × [0,1)`. -/
def crossMarkMean (μ : Measure Ω) (ν : Kernel Ω (ℝ × A)) (κ : Kernel Ω (ℝ × B)) (v : A → ℝ) (w : B → ℝ) :=
  μ.bind fun x => squareMarks 1 (crossing v w (ν x) (κ x))

variable [AddAction (ℤ × ℤ) Ω] (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w) (sep : Transverse v w)
include K L

theorem IsStripKernel.aemeasurable_crossCount (r : ℝ) {T : Set (A × B)} (hT : MeasurableSet T) :
    AEMeasurable (fun x => crossing v w (ν x) (κ x) (crossSquare r ×ˢ T)) μ := by
  simpa only [Function.comp_def, squareMarks_apply _ _ hT] using
    (Measure.measurable_coe hT).comp_aemeasurable (K.aemeasurable_squareMarks L r)

theorem IsStripKernel.crossMarkMean_apply {T : Set (A × B)} (hT : MeasurableSet T) :
    crossMarkMean μ ν κ v w T = ∫⁻ x, crossing v w (ν x) (κ x) (crossSquare 1 ×ˢ T) ∂μ := by
  rw [crossMarkMean, Measure.bind_apply hT (K.aemeasurable_squareMarks L 1)]; simp only [squareMarks_apply _ _ hT]

variable [MeasurableConstVAdd (ℤ × ℤ) Ω] [IsProbabilityMeasure μ]
  (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
include erg sep

/-- Expected mark law of **all ordered crossings** in the actual unit square,
not a product joining of environments. Works on arbitrary measurable mark
spaces, including speed atoms, zero factors and null-boundary failures at
microscopic positions. The only moment inputs are the two strip first moments. -/
theorem IsStripKernel.crossMarkMean_eq : crossMarkMean μ ν κ v w =
    crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ) := by
  let _ := K.finite_markMarginal; let _ := L.finite_markMarginal
  let d := crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)
  let _ : IsFiniteMeasure d := finite_crossIntensity K.speed_bound L.speed_bound _ _
  change _ = d; symm; apply Measure.ext_prod; intro s t hs ht
  rw [K.crossMarkMean_apply L (hs.prod ht)]; symm
  obtain ⟨k,hk,he⟩ := K.exists_crossRect_subseq L erg sep hs ht (R := fun n => (n:ℝ)) tendsto_natCast_atTop_atTop
  apply erg.lintegral_eq_of_crossBoxLimit (K.aemeasurable_crossCount L 1 (hs.prod ht))
    ((K.ae_square_finite L sep).mono fun x hx => hx _ _) (measure_lt_top d _) hk.tendsto_atTop
  filter_upwards [K.ae_crossBoxMean L sep (hs.prod ht), he] with x hx he'
  exact he'.congr fun i => (hx (k i)).symm

/-- Extended integral form: all measurable, nonnegative joint mark tests (bounded or not). -/
theorem IsStripKernel.lintegral_squareMarks {f : A × B → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ z, f z ∂squareMarks 1 (crossing v w (ν x) (κ x)) ∂μ) =
    ∫⁻ z, crossJac v w z * f z ∂(stripMarkMarginal μ ν).prod (stripMarkMarginal μ κ) := by
  rw [← Measure.lintegral_bind (K.aemeasurable_squareMarks L 1) hf.aemeasurable]
  change (∫⁻ z, f z ∂crossMarkMean μ ν κ v w) = _
  rw [K.crossMarkMean_eq L sep erg, crossIntensity, lintegral_withDensity_eq_lintegral_mul _
    (measurable_crossJac K.measurable_speed L.measurable_speed) hf]; rfl

/-- In particular even the total (untruncated) unit count is integrable. -/
theorem IsStripKernel.crossCount_moment {T : Set (A × B)} (hT : MeasurableSet T) :
    (∫⁻ x, crossing v w (ν x) (κ x) (crossSquare 1 ×ˢ T) ∂μ) < ∞ := by
  let _ := K.finite_markMarginal; let _ := L.finite_markMarginal
  let _ := finite_crossIntensity K.speed_bound L.speed_bound (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)
  rw [← K.crossMarkMean_apply L hT, K.crossMarkMean_eq L sep erg]; exact measure_lt_top _ _

theorem IsStripKernel.integrable_crossCount {T : Set (A × B)} (hT : MeasurableSet T) :
    Integrable (fun x => (crossing v w (ν x) (κ x)).real (crossSquare 1 ×ˢ T)) μ :=
  integrable_toReal_of_lintegral_ne_top (K.aemeasurable_crossCount L 1 hT) (K.crossCount_moment L sep erg hT).ne

/-- In real units, the expected number of crossings, without any mark filter. -/
theorem IsStripKernel.integral_unit_crossings :
    (∫ x, (crossing v w (ν x) (κ x)).real (Prod.fst ⁻¹' crossSquare 1) ∂μ) =
    ∫ z, |v z.1 - w z.2| ∂(stripMarkMarginal μ ν).prod (stripMarkMarginal μ κ) := by
  have hm : Measurable (fun z : A × B => |v z.1 - w z.2|) :=
    ((K.measurable_speed.comp measurable_fst).sub (L.measurable_speed.comp measurable_snd)).abs
  rw [← prod_univ]
  simp only [measureReal_def]
  rw [integral_toReal (K.aemeasurable_crossCount L 1 MeasurableSet.univ)
    ((K.ae_square_finite L sep).mono fun x hx => hx _ _), ← K.crossMarkMean_apply L MeasurableSet.univ,
    K.crossMarkMean_eq L sep erg, crossIntensity, withDensity_apply _ .univ, Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hm.aestronglyMeasurable]; rfl

/-- After the moment bootstrap, full-sequence L¹ convergence (integer scales)
for **any measurable joint mark set**, not just rectangles or continuity sets. -/
theorem IsStripKernel.tendsto_crossCount {T : Set (A × B)} (hT : MeasurableSet T) :
    Tendsto (fun n : ℕ => ∫ x, |((n:ℝ)*n)⁻¹ * (crossing v w (ν x) (κ x)).real (crossSquare n ×ˢ T) -
      (crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)).real T| ∂μ) atTop (𝓝 0) := by
  have H := erg.tendsto_latticeBoxMean_count (K.aemeasurable_crossCount L 1 hT) (K.crossCount_moment L sep erg hT)
    (fun _ : ℕ => 0) (tendsto_id (α := ℕ) (x := atTop)) tendsto_id
  simp only [← K.crossMarkMean_apply L hT, K.crossMarkMean_eq L sep erg] at H
  refine H.congr fun n => integral_congr_ae ?_
  filter_upwards [K.ae_crossBoxMean L sep hT] with x hx using congrArg (fun r => |r - _|) (hx n)

end
end E101.Stationary

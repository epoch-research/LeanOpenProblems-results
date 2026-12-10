import Mathlib
import Submission.HNTemp.FramePackets14

/-!
# Translation integrals on the complex plane

For a finite measure `ν ≪ volume`, integration of `f (x + ·)` against `ν`
is continuous in `x` if `f` is bounded and volume-a.e. measurable. We write
`ν` in terms of its Radon–Nikodym density `ρ` and pair `f : L∞` with the
translate `ρ (-x + ·) : L¹`. No Borel measurability of `f` is required.
-/

namespace HNOpenTriangle

open MeasureTheory
open scoped ENNReal

variable {ν : Measure ℂ} {f : ℂ → ℝ}

/-- Every translate is `ν`-a.e. measurable, not just almost every translate. -/
theorem aemeasurable_add_of_ac (hν : ν ≪ volume) (hf : AEMeasurable f volume) (x : ℂ) :
    AEMeasurable (fun y ↦ f (x + y)) ν :=
  hf.comp_quasiMeasurePreserving
    ((measurePreserving_add_left volume x).quasiMeasurePreserving.mono_left hν)

/-- Under a finite absolutely continuous law, each section is integrable. -/
theorem integrable_add_of_ac [IsFiniteMeasure ν] (hν : ν ≪ volume)
    (hf : AEMeasurable f volume) (hb : ∀ z, |f z| ≤ 1) (x : ℂ) :
    Integrable (fun y ↦ f (x + y)) ν :=
  Integrable.of_bound (aemeasurable_add_of_ac hν hf x).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ hb (x + y))

/-- The unit pointwise bound gives the total mass as a uniform bound on the integral. -/
theorem abs_integral_add_le_mass (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hb : ∀ z, |f z| ≤ 1) (x : ℂ) :
    |∫ y, f (x + y) ∂ν| ≤ ν.real Set.univ := by
  simpa only [Real.norm_eq_abs, one_mul] using
    (norm_integral_le_of_norm_le_const (μ := ν) (f := fun y ↦ f (x + y)) (C := 1)
      (ae_of_all _ fun y ↦ hb (x + y)))

/-- In fact, essential boundedness of `f` for volume suffices. -/
theorem continuous_integral_add_of_memLp [IsFiniteMeasure ν] (hν : ν ≪ volume)
    (hf : MemLp f ∞ volume) : Continuous (fun x : ℂ ↦ ∫ y, f (x + y) ∂ν) := by
  let ρ : ℂ → ℝ := fun y ↦ (ν.rnDeriv volume y).toReal
  have hρ : MemLp ρ 1 volume := memLp_one_iff_integrable.mpr Measure.integrable_toReal_rnDeriv
  let T (x : ℂ) : Lp ℝ 1 (volume : Measure ℂ) := DomAddAct.mk (-x) +ᵥ hρ.toLp ρ
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hT : Continuous T := (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
  have hrep (x : ℂ) : ⇑(T x) =ᵐ[volume] fun z ↦ ρ (-x + z) := by
    dsimp only [T]
    rw [DomAddAct.mk_vadd_toLp]
    exact MemLp.coeFn_toLp _
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure ℂ) ∞ 1 (hf.toLp f)
  refine (P.continuous.comp hT).congr fun x ↦ ?_
  change P (T x) = _
  dsimp only [P]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  calc
    ∫ z, hf.toLp f z * T x z = ∫ z, ρ (-x + z) * f z := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, hrep x] with z hz hρz
      rw [hz, hρz, mul_comm]
    _ = ∫ y, ρ y * f (x + y) := by
      simpa only [neg_add_cancel_left] using
        (integral_add_left_eq_self (μ := volume) (fun z ↦ ρ (-x + z) * f z) x).symm
    -- This is change of density via `Measure.withDensity_rnDeriv_eq _ _ hν`.
    _ = ∫ y, f (x + y) ∂ν := integral_toReal_rnDeriv_mul hν

/-- A finite absolutely continuous measure smooths bounded a.e.-measurable functions
under translation. -/
theorem continuous_integral_add_of_ac [IsFiniteMeasure ν] (hν : ν ≪ volume)
    (hf : AEMeasurable f volume) (hb : ∀ z, |f z| ≤ 1) :
    Continuous (fun x : ℂ ↦ ∫ y, f (x + y) ∂ν) :=
  continuous_integral_add_of_memLp hν
    (memLp_top_of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb))

section Map

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}

/-- Parameterized sections, when the displacement `g` has absolutely continuous law. -/
theorem aemeasurable_add_comp_of_map_ac (hg : AEMeasurable g μ) (hac : μ.map g ≪ volume)
    (hf : AEMeasurable f volume) (x : ℂ) : AEMeasurable (fun a ↦ f (x + g a)) μ :=
  (aemeasurable_add_of_ac hac hf x).comp_aemeasurable hg

theorem integrable_add_comp_of_map_ac [IsFiniteMeasure μ] (hg : AEMeasurable g μ)
    (hac : μ.map g ≪ volume) (hf : AEMeasurable f volume) (hb : ∀ z, |f z| ≤ 1) (x : ℂ) :
    Integrable (fun a ↦ f (x + g a)) μ :=
  Integrable.of_bound (aemeasurable_add_comp_of_map_ac hg hac hf x).aestronglyMeasurable 1
    (ae_of_all _ fun a ↦ hb (x + g a))

/-- Pushforward form: no density calculation on the parameter space is required. -/
theorem continuous_integral_add_comp_of_map_ac [IsFiniteMeasure μ] (hg : AEMeasurable g μ)
    (hac : μ.map g ≪ volume) (hf : AEMeasurable f volume) (hb : ∀ z, |f z| ≤ 1) :
    Continuous (fun x : ℂ ↦ ∫ a, f (x + g a) ∂μ) :=
  (continuous_integral_add_of_ac hac hf hb).congr fun x ↦
    integral_map hg (aemeasurable_add_of_ac hac hf x).aestronglyMeasurable

end Map

end HNOpenTriangle

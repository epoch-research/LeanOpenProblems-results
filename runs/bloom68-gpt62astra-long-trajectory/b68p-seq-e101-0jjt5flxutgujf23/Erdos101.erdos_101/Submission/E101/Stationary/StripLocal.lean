import Submission.E101.Stationary.StripMarked

/-! # Rescaled empirical offset measures and their local product limit

The normalization is `1/R`, not division by the observed mass. Tests on
bounded height intervals identify `dH × stripMarkMarginal μ ν`. This file
needs no topology on marks and works for *any* measurable mark subset,
including sets with positive boundary mass.
-/

namespace E101.Stationary
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- Change to macroscopic height coordinates, leaving the code untouched. -/
def offsetScale (R : ℝ) (p : ℝ × A) : ℝ × A := (p.1 / R, p.2)

@[fun_prop] theorem measurable_offsetScale (R : ℝ) : Measurable (offsetScale (A := A) R) := by unfold offsetScale; fun_prop

omit [MeasurableSpace A] in
theorem preimage_offsetSlab_scale {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    offsetScale (A := A) R ⁻¹' offsetSlab a b = offsetSlab (a*R) (b*R) := by
  ext p; exact and_congr (le_div_iff₀ hR) (div_lt_iff₀ hR)

/-- `(1/R) (h,z ↦ (h/R,z))_* m`. Only positive `R` enter the limit. -/
def empiricalOffset (m : Measure (ℝ × A)) (R : ℝ) : Measure (ℝ × A) :=
  ENNReal.ofReal R⁻¹ • m.map (offsetScale R)

theorem empiricalOffset_finite {m : Measure (ℝ × A)} (hm : ∀ a b, m (offsetSlab a b) < ∞) (R a b : ℝ) :
    empiricalOffset m R (offsetSlab a b) < ∞ := by
  by_cases hR : 0 < R
  · rw [empiricalOffset, Measure.smul_apply, Measure.map_apply (measurable_offsetScale R) (measurableSet_offsetSlab a b),
      preimage_offsetSlab_scale hR]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hm _ _)
  · simp [empiricalOffset, ENNReal.ofReal_of_nonpos (inv_nonpos.mpr (le_of_not_gt hR))]

theorem stripIntegral_empiricalOffset (m : Measure (ℝ × A)) (w : StripWeight A) {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    stripIntegral (empiricalOffset m R) w a b = stripIntegral m w (a*R) (b*R) / R := by
  have hw : Measurable (fun p : ℝ × A => w p.2) := w.measurable.comp measurable_snd
  rw [stripIntegral, empiricalOffset, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le),
    setIntegral_map (measurableSet_offsetSlab _ _) hw.aestronglyMeasurable (measurable_offsetScale R).aemeasurable,
    preimage_offsetSlab_scale hR, div_eq_inv_mul]; rfl

/-- Deterministic, locally finite in height, generally *not* a probability. -/
def stripLimitMeasure (μ : Measure Ω) (ν : Kernel Ω (ℝ × A)) : Measure (ℝ × A) := volume.prod (stripMarkMarginal μ ν)

theorem stripIntegral_prod (ρ : Measure A) [IsFiniteMeasure ρ] (w : A → ℝ) {a b : ℝ} (hab : a ≤ b) :
    stripIntegral (volume.prod ρ) w a b = (b-a) * ∫ z, w z ∂ρ := by
  rw [stripIntegral, show offsetSlab a b = Ico a b ×ˢ (univ : Set A) from prod_univ.symm,
    ← Measure.prod_restrict, Measure.restrict_univ, integral_fun_snd, measureReal_restrict_apply_univ, Real.volume_real_Ico_of_le hab,
    smul_eq_mul]

theorem stripIntegral_indicator (m : Measure (ℝ × A)) (a b : ℝ) {s : Set A} (hs : MeasurableSet s) :
    stripIntegral m (StripWeight.indicator s hs) a b = m.real (Ico a b ×ˢ s) := by
  have e : (fun p : ℝ × A => StripWeight.indicator s hs p.2) = (Prod.snd ⁻¹' s).indicator (1 : ℝ × A → ℝ) := by
    ext p; by_cases hp : p.2 ∈ s <;> simp [StripWeight.indicator, hp]
  rw [stripIntegral, e, integral_indicator_one (hs.preimage measurable_snd), measureReal_restrict_apply (hs.preimage measurable_snd)]
  congr 1; ext p; exact and_comm

variable [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Kernel Ω (ℝ × A)} {v : A → ℝ}

namespace IsStripKernel
variable (K : IsStripKernel μ ν v) (h : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
include K h

/-- Local product formula in L¹, in terms of the actual rescaled measures. -/
theorem tendsto_empiricalOffset (w : StripWeight A) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun R : ℝ => ∫ x, |stripIntegral (empiricalOffset (ν x) R) w a b -
      stripIntegral (stripLimitMeasure μ ν) w a b| ∂μ) atTop (𝓝 0) := by
  let _ := K.finite_markMarginal
  refine (K.tendsto_stripIntegral w h hab).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  simp only [stripLimitMeasure, stripIntegral_prod _ _ hab, stripIntegral_empiricalOffset _ _ hR]

/-- Pathwise rectangle criterion for countable families, with no conditions
on the boundaries of the mark sets. -/
theorem exists_empiricalOffset_rect_subseq {J : Type*} [Countable J] {a b : J → ℝ} (s : J → Set A)
    (hs : ∀ j, MeasurableSet (s j)) (hab : ∀ j, a j ≤ b j) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ j,
      Tendsto (fun n => (empiricalOffset (ν x) (R (k n))).real (Ico (a j) (b j) ×ˢ s j)) atTop
        (𝓝 ((stripLimitMeasure μ ν).real (Ico (a j) (b j) ×ˢ s j))) := by
  let _ := K.finite_markMarginal
  obtain ⟨k, hk, he⟩ := K.exists_stripIntegral_subseq h (fun j => StripWeight.indicator (s j) (hs j)) hab hR
  refine ⟨k, hk, he.mono fun x hx j => ?_⟩
  rw [← stripIntegral_indicator _ _ _ (hs j), stripLimitMeasure, stripIntegral_prod _ _ (hab j)]
  refine (hx j).congr' ?_
  filter_upwards [(hR.comp hk.tendsto_atTop).eventually_gt_atTop 0] with n hn
  exact (stripIntegral_empiricalOffset _ _ hn _ _).symm.trans (stripIntegral_indicator _ _ _ (hs j))

end IsStripKernel
end
end E101.Stationary

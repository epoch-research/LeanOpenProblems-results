import Submission.HNRadial.OrdinarySample

/-! # Feasible measurable palettes from unrestricted graph colorability

The witness is a single Borel partition: its weights are indicators, not merely
fractional weights. The same partition works for every s-finite law concentrated
on unit displacements. No measurability assumption on the input coloring is used.
-/

noncomputable section
namespace HNRadial
open MeasureTheory SimpleGraph

/-- The overlap condition uses `x - u`; the Borel properness event allows exchanging
sites and directions by Fubini. No invariance under `u ↦ -u` is needed for `σ`. -/
theorem ae_edge_for_unit_law {k : ℕ} {c : ℂ → Fin k} (hm : Measurable c)
    (hc : ∀ u : ℂ, ‖u‖ = 1 → ∀ᵐ x ∂volume, c x ≠ c (x - u))
    (σ : Measure ℂ) [SFinite σ] (hu : ∀ᵐ u ∂σ, ‖u‖ = 1) :
    ∀ᵐ x ∂volume, ∀ᵐ u ∂σ, c x ≠ c (x - u) := by
  have hB : MeasurableSet {z : ℂ × ℂ | c z.1 ≠ c (z.1 - z.2)} :=
    (measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp (measurable_fst.sub measurable_snd))).compl
  exact (Measure.ae_ae_comm (p := fun x u => c x ≠ c (x - u)) hB).mpr (hu.mono hc)

/-- These are the four clauses of `HNMin.Feas σ Set.univ p`. They are written out
so this radial branch can be imported with the measurable branch regardless of
where the latter stages its definition of `HNMin.Feas`. -/
abbrev FeasibleOnPlane {k : ℕ} (σ : Measure ℂ) (p : Fin k → ℂ → ℝ) : Prop :=
  (∀ i, Measurable (p i)) ∧ (∀ i, ∀ᵐ x ∂volume, 0 ≤ p i x) ∧
    (∀ᵐ x ∂volume, ∑ i, p i x = Set.univ.indicator (fun _ => (1 : ℝ)) x) ∧
    (∀ i, ∀ᵐ x ∂volume, ∀ᵐ u ∂σ, p i x * p i (x - u) = 0)

/-- A single feasible palette works for every unit displacement law simultaneously. -/
theorem universal_feas_of_colorable {k : ℕ} (h : (UnitDistancePlaneGraph Set.univ).Colorable k) :
    ∃ p : Fin k → ℂ → ℝ, ∀ (σ : Measure ℂ) [SFinite σ],
      (∀ᵐ u ∂σ, ‖u‖ = 1) → FeasibleOnPlane σ p := by
  obtain ⟨c, hm, hc⟩ := sample_complex h
  let p : Fin k → ℂ → ℝ := fun i x => if c x = i then 1 else 0
  refine ⟨p, fun σ _ hu => ⟨fun i => ?_, fun i => ?_, ?_, fun i => ?_⟩⟩
  · exact measurable_const.ite (hm (measurableSet_singleton i)) measurable_const
  · exact ae_of_all _ fun x => by simp only [p]; split <;> norm_num
  · exact ae_of_all _ fun x => by simp [p]
  · filter_upwards [ae_edge_for_unit_law hm hc σ hu] with x hx
    filter_upwards [hx] with u he
    by_cases hi : c x = i
    · have hn : c (x - u) ≠ i := fun hz => he (hi.trans hz.symm)
      simp [p, hn]
    · simp [p, hi]

/-- Finite-palette form with the exact ordinary chromatic-number premise from the problem. -/
theorem ordinary_feas (h : (UnitDistancePlaneGraph Set.univ).chromaticNumber ≤ 5)
    (σ : Measure ℂ) [SFinite σ] (hu : ∀ᵐ u ∂σ, ‖u‖ = 1) :
    ∃ p : Fin 5 → ℂ → ℝ, FeasibleOnPlane σ p := by
  have hc : (UnitDistancePlaneGraph Set.univ).Colorable 5 := chromaticNumber_le_iff_colorable.mp h
  obtain ⟨p, hp⟩ := universal_feas_of_colorable hc
  exact ⟨p, hp σ hu⟩

end HNRadial

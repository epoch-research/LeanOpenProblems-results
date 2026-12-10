import Submission.E22Palm.Intensity
import Submission.E22Palm.LineClock
import Submission.Scratch7Core.Fiber

/-!
# Borel thinnings of the original observer arrays

`EventFrame.link` constructs the physical input to `FiberRate.positive_core`. The output
`Thinning` uses a *single* event mask; the forward and backward counts are of those very same
surviving events in actual half-open time windows. Rates hold for every retained name of almost
every ordinary sample. Neither lattice ergodicity nor a probability-normalized Palm law is used.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Erdos101.LinePalm.EventFrame
variable {Ω I J : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace J]
    [Countable I] [Countable J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    {μ : Measure Ω} [SFinite μ] {A : Observers Ω μ} {Q : Roster A I} {P : Roster A J}
    (D : EventFrame A Q P)

/-- The geometric constructor, not an assumed incidence-budget relationship. -/
def link (hunit : D.ν univ ≠ ∞) : FiberRate.IntensityLink (X := fun _ : Fin 4 => Ω × I)
    D.ν (fun _ => D.ρ) (fun _ => ⇑(D.clock 1)) D.proj where
  proj_measurable := D.measurable_proj
  count := D.count
  integrable_count := D.integrable_count hunit
  transport s {_F} {_B} hF hB _ := D.integral_count hunit s hF hB

/-- In a total (all-real) line roster the literal ambient `Observers.lineTime` API. -/
def lineTimeLink (hall : D.lines.carrier = univ) (h : (labelled A Q).LineLaw D.m D.b)
    (hunit : D.ν univ ≠ ∞) : FiberRate.IntensityLink (X := fun _ : Fin 4 => Ω × I)
    D.ν (fun _ => D.ρ) (fun _ => ⇑((labelled A Q).lineTime h D.m_meas D.b_meas 1)) D.proj := by
  rw [← D.clock_eq_lineTime hall h]
  exact D.link hunit

/-- A kept event in its unit cell is precisely the same event (not a new independent flag). -/
theorem ν_kept {F} (hF : MeasurableSet F) : D.ν (D.kept F) = D.ν F := by
  rw [ν, Measure.restrict_apply (D.measurableSet_kept hF), Measure.restrict_apply hF]
  congr 1
  ext z
  by_cases h : z ∈ D.unitMarks
  · simp only [kept, mem_inter_iff, mem_preimage, D.center_on_unit h, h.1, h, true_and, and_true]
  · simp only [mem_inter_iff, h, and_false]

theorem proj_mem_iff {z} (hz : z ∈ D.events.carrier) (s B) :
    D.proj s z ∈ B ↔ D.parent s z ∈ D.fill B := ⟨fun h => ⟨D.parent_active s z hz,h⟩, And.right⟩

/-- Extend the entire event test, with *all* four true parents. The time part of centering
changes the parent's clock, so this equality uses clock invariance of the root masks. -/
theorem kept_surviving (E : Set (Ω × J)) (a : Fin 4 → Set (Ω × I))
    (hi : ∀ s, D.clock 1 ⁻¹' a s = a s) :
    D.kept (FiberRate.IntensityLink.surviving (π := D.proj) E a) =
      D.kept E ∩ ⋂ s, D.parent s ⁻¹' D.fill (a s) := by
  ext z
  by_cases hz : z ∈ D.events.carrier
  · have h (s : Fin 4) : D.proj s (D.center z) ∈ a s ↔ D.parent s z ∈ D.fill (a s) := by
      rw [D.proj_mem_iff (D.center_mem_unit hz).1, center, D.parent_shift _ _ _ _ hz,
        D.fill_shift (hi s)]
    simp only [kept, FiberRate.IntensityLink.surviving, mem_inter_iff, mem_preimage, mem_iInter, h, hz, true_and]
  · simp only [kept, mem_inter_iff, hz, false_and]

/-- Actual time-cell identity for the common clock, on every active name. -/
theorem birkhoff_eq_cells {C : ℤ → (Ω × I) → ℝ≥0∞} (H : CellLaw (labelled A Q) C)
    (j : ℤ) (n : ℕ) (l : Ω × I) (hl : l ∈ D.lines.carrier) :
    birkhoffAverage ℝ (D.tick j) (fun x => (C 0 x).toReal) n l = cellMean C j n l := by
  have hi (k : ℕ) : (D.tick j)^[k] l = D.tick ((k : ℤ)*j) l := by
    induction k with
    | zero => simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, D.tick_zero]
    | succ k ih => rw [Function.iterate_succ_apply', ih, D.tick_add, Nat.cast_succ, add_mul, one_mul, add_comm j]
  simp only [Scratch7Birkhoff.birkhoffAverage_eq_sum_div, cellMean, hi, D.tick_active _ _ hl,
    Observers.step, H.cov, add_zero]

theorem ae_cells_finite {C : ℤ → (Ω × I) → ℝ≥0∞} (H : CellLaw (labelled A Q) C)
    (hu : ∫⁻ x, C 0 x ∂D.ρ ≠ ∞) : ∀ᵐ l ∂D.ρ, ∀ d, C d l ≠ ∞ := by
  apply ae_all_iff.mpr
  intro d
  have he := (D.clock_preserving d).quasiMeasurePreserving.ae (ae_lt_top (H.meas 0) hu)
  have ha : ∀ᵐ l ∂D.ρ, l ∈ D.lines.carrier := ae_restrict_of_ae (ae_restrict_mem D.lines.meas)
  filter_upwards [he,ha] with l h hl
  change C 0 (D.tick d l) < ∞ at h
  simpa only [D.tick_active d l hl, Observers.step, H.cov, add_zero] using h.ne

/-- All data of the thinning live on the original named products. For a line used in slot `s`,
read `D.fill (a s)`; the ordinary surviving event array is `D.kept F`. -/
structure Thinning (E : Set (Ω × J)) where
  F : Set (Ω × J)
  a : Fin 4 → Set (Ω × I)
  c : ℝ
  pos : 0 < c
  exact_marks : F = FiberRate.IntensityLink.surviving (π := D.proj) E a
  measurable_F : MeasurableSet F
  half_mass : D.ν.real E / 2 ≤ D.ν.real F
  measurable_a (s) : MeasurableSet (a s)
  invariant (s) : D.clock 1 ⁻¹' a s = a s
  slot_rates : ∀ᵐ ω ∂μ, ∀ (s : Fin 4) (i : I), (ω,i) ∈ D.fill (a s) →
    c ≤ cellRate (D.cells s F) (ω,i) ∧
      HasWindowRate D.times (D.weights s F) (ω,i) (cellRate (D.cells s F) (ω,i))

/-- f377 applied to the concrete observer construction. No nonzero line-mass assumption. -/
theorem positive_thinning (hline : D.ρ univ ≠ ∞) (hunit : D.ν univ ≠ ∞) {E : Set (Ω × J)}
    (hE : MeasurableSet E) (hpos : 0 < D.ν.real E) : Nonempty (D.Thinning E) := by
  let : IsFiniteMeasure D.ν := ⟨lt_top_iff_ne_top.mpr hunit⟩
  let : IsFiniteMeasure D.ρ := ⟨lt_top_iff_ne_top.mpr hline⟩
  let C := D.link hunit
  obtain ⟨F,a,c,hc,eq,fm,budget,am,rate⟩ := FiberRate.positive_core
    (fun _ => D.clock 1) (fun _ => D.clock_preserving 1) C hE hpos
  refine ⟨⟨F,a,c,hc,eq,fm,budget,fun s => (am s).1,fun s => (am s).2,?_⟩⟩
  apply ae_all_iff.mpr
  intro s
  let N := D.cells s F
  have H : CellLaw (labelled A Q) N := D.cells_law s fm
  have hr : ∀ᵐ l ∂D.ρ, l ∈ D.fill (a s) → l ∈ rateEligible N c := by
    filter_upwards [rate s, D.ae_cells_finite H (D.lintegral_cells_finite hunit s fm),
      ae_restrict_mem (μ := (μ.prod Measure.count).restrict D.lines.carrier) (measurableSet_strip D.b_meas)] with l h hfin hstrip hl
    have hroot : l ∈ a s := (labelled A Q).wrap_on_strip hstrip ▸ (show (labelled A Q).wrap D.b l ∈ a s from hl.2)
    obtain ⟨hle,hp,hm⟩ := h hroot
    refine ⟨_,hle,⟨hfin,?_,?_⟩⟩
    · exact hp.congr (fun n => D.birkhoff_eq_cells H 1 n l hl.1)
    · exact hm.congr (fun n => D.birkhoff_eq_cells H (-1) n l hl.1)
  have hh := D.ae_all_active (p := fun l => l ∈ D.fill (a s) → l ∈ rateEligible N c)
    (fun k l _ => by rw [D.fill_vert, H.rateEligible_vert]) hr
  filter_upwards [hh] with ω hω i hi
  obtain ⟨r,hcr,hr'⟩ := hω i hi.1 hi
  exact hr'.rate_eq.symm ▸ ⟨hcr,(hasCellRate_iff_windows ..).mp hr'⟩

/-- The ordinary unit cell has positive finite *counting mass*, not just a nonempty sample.
The line hypothesis is also an unnormalized, masked, first moment. -/
theorem unit_thinning (hline : (μ.prod Measure.count) (strip D.b ∩ D.lines.carrier) ≠ ∞)
    (hpositive : (μ.prod Measure.count) D.unitMarks ≠ 0)
    (hfinite : (μ.prod Measure.count) D.unitMarks ≠ ∞) : Nonempty (D.Thinning D.unitMarks) := by
  have hl : D.ρ univ ≠ ∞ := by rwa [ρ, Measure.restrict_apply_univ, Measure.restrict_apply (measurableSet_strip D.b_meas)]
  have hu : D.ν univ ≠ ∞ := by rwa [ν, Measure.restrict_apply_univ]
  apply D.positive_thinning hl hu D.measurableSet_unitMarks
  rw [measureReal_def, ν, Measure.restrict_apply D.measurableSet_unitMarks, inter_self]
  exact ENNReal.toReal_pos hpositive hfinite

variable {D} {E : Set (Ω × J)} (K : D.Thinning E)

/-- Ordinary masks are exactly covariant and define exactly the surviving four-parent events. -/
theorem Thinning.actual_marks : D.kept K.F = D.kept E ∩ ⋂ s, D.parent s ⁻¹' D.fill (K.a s) := by
  rw [K.exact_marks, D.kept_surviving E K.a K.invariant]

theorem Thinning.actual_half : D.ν.real E / 2 ≤ D.ν.real (D.kept K.F) := by
  simpa only [measureReal_def, D.ν_kept K.measurable_F] using K.half_mass

theorem Thinning.actual_line_shift (s n k l) :
    (labelled A Q).shift n k l ∈ D.fill (K.a s) ↔ l ∈ D.fill (K.a s) := D.fill_shift (K.invariant s) n k l

/-- When the seed is the active unit cell, *every* globally kept event is exactly an active
event with all four actual parents kept. No outside-the-cell exception or a.e. qualifier. -/
theorem Thinning.mem_unit_kept (K : D.Thinning D.unitMarks) (z : Ω × J) :
    z ∈ D.kept K.F ↔ z ∈ D.events.carrier ∧ ∀ s, D.parent s z ∈ D.fill (K.a s) := by
  rw [K.actual_marks]
  simp only [mem_inter_iff, mem_iInter, mem_preimage, kept]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,D.center_mem_unit h.1⟩,h.2⟩⟩

end Erdos101.LinePalm.EventFrame
